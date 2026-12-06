#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <immintrin.h>
#include <limits>
#include <random>
#include <string>
#include <vector>
#include <cassert>
using namespace std;
using Pair=pair<float,long long>;
auto cmp=[](float a,float b){return (isnan(a)&&!isnan(b))||a>b;};
constexpr int cap=4096;
struct Work{
 vector<Pair> pairs;
 vector<float> values,he;
 array<float,2048> seed;
 array<float,cap+512> kept;
 Work(int n,int k,bool baseline=true):pairs(baseline?n:0),values(baseline?n:0),he(k){}
 float stock(const float *x,int n,int k){
   for(int i=0;i<n;i++)pairs[i]={x[i],i};
   auto c=[](const Pair&a,const Pair&b){return cmp(a.first,b.first);};
   if(k*64<=n)partial_sort(pairs.begin(),pairs.begin()+k,pairs.begin()+n,c);
   else{nth_element(pairs.begin(),pairs.begin()+k-1,pairs.begin()+n,c);
      sort(pairs.begin(),pairs.begin()+k-1,c);}
   return pairs[k-1].first;
 }
 float nth(const float*x,int n,int k){
    if((int)values.size()<n)values.resize(n);
    copy_n(x,n,values.data());nth_element(values.begin(),values.begin()+k-1,values.begin()+n,cmp);return values[k-1];
 }
 float heap(const float*x,int n,int k) {
    copy_n(x,k,he.begin());make_heap(he.begin(),he.begin()+k,cmp);
    for(int i=k;i<n;i++)if(cmp(x[i],he[0])){
      pop_heap(he.begin(),he.begin()+k,cmp);he[k-1]=x[i];push_heap(he.begin(),he.begin()+k,cmp);
    }
    return he[0];
 }
 float block_heap(const float*x,int n,int k) {
    copy_n(x,k,he.begin());make_heap(he.begin(),he.begin()+k,cmp);
    int i=k;
    auto add=[&](float z){if(cmp(z,he[0])){
      pop_heap(he.begin(),he.begin()+k,cmp);he[k-1]=z;push_heap(he.begin(),he.begin()+k,cmp);
    }};
    for(;i+8<=n;i+=8){
      if(isnan(he[0]))return he[0];
      auto b=(unsigned)_mm256_movemask_ps(_mm256_cmp_ps(_mm256_loadu_ps(x+i),
                                                        _mm256_set1_ps(he[0]),_CMP_NLE_UQ));
      while(b){add(x[i+countr_zero(b)]);b&=b-1;}
    }
    for(;i<n;i++)add(x[i]);
    return he[0];
 }
 float guarded(const float*x,int n,int k) {
    if(n<4096||k>512)return nth(x,n,k);
    copy_n(x,k,he.begin());make_heap(he.begin(),he.begin()+k,cmp);
    int i=k, updates=0;
    auto add=[&](float z){if(cmp(z,he[0])){
      ++updates;
      pop_heap(he.begin(),he.begin()+k,cmp);he[k-1]=z;push_heap(he.begin(),he.begin()+k,cmp);
    }};
    for(;i+8<=n;i+=8){
      if(isnan(he[0]))return he[0];
      auto b=(unsigned)_mm256_movemask_ps(_mm256_cmp_ps(_mm256_loadu_ps(x+i),
                                                        _mm256_set1_ps(he[0]),_CMP_NLE_UQ));
      while(b){add(x[i+countr_zero(b)]);b&=b-1;}
      if(updates>=768)return cert(x,n,k);
    }
    for(;i<n;i++)add(x[i]);
    return he[0];
 }
 float cert(const float*x,int n,int k){
   if(n<4096||k>512)return nth(x,n,k);
   const int m=2048;
   if(m<k)return nth(x,n,k);
   for(int i=0;i<m;i++)seed[i]=x[(long long)i*n/m];
   nth_element(seed.begin(),seed.begin()+k-1,seed.end(),cmp);
   float t=seed[k-1];
   if(isnan(t))return nth(x,n,k);
   int count=0; const __m256 t8=_mm256_set1_ps(t);
   int i=0;
   for(;i+8<=n;i+=8){
      const __m256 in=_mm256_loadu_ps(x+i);
      unsigned b=(unsigned)_mm256_movemask_ps(_mm256_cmp_ps(in,t8,_CMP_NLE_UQ));
      if(b==0)continue;
      while(b){
         float z=x[i+countr_zero(b)]; b&=b-1;
         if(isnan(z)||count==cap)return nth(x,n,k);
         kept[count++]=z;
      }
   }
   for(;i<n;i++){
      if(isnan(x[i]))return nth(x,n,k);
      if(x[i]>t){if(count==cap)return nth(x,n,k);kept[count++]=x[i];}
   }
   if(count<k)return t;
   nth_element(kept.begin(),kept.begin()+k-1,kept.begin()+count,greater<float>{});
   return kept[k-1];
 }
};
static void filter(const float*x,float*y,int n,float z){
   __m256 t=_mm256_set1_ps(z), f=_mm256_set1_ps(-numeric_limits<float>::infinity());
   int i=0;for(;i+8<=n;i+=8){
      __m256 a=_mm256_loadu_ps(x+i);
      _mm256_storeu_ps(y+i,_mm256_blendv_ps(a,f,_mm256_cmp_ps(a,t,_CMP_LT_OQ)));
   }
   for(;i<n;i++)y[i]=x[i]<z?-numeric_limits<float>::infinity():x[i];
}
volatile double sink=0;
static void run(const string& label, const vector<float>& data,int n,int k,int repeats) {
 int rows=data.size()/n;vector<float> out(n);
 Work w(n,k); vector<float> expected(n);
 using Method=float(Work::*)(const float*,int,int);
 const Method fn[]={&Work::stock,&Work::nth,&Work::heap,&Work::block_heap,&Work::cert,&Work::guarded};
 const char* names[]={"pair partial_sort","value nth_element","streaming heap","AVX2 block heap","certificate","guarded AVX2 heap"};
 for(int r=0;r<rows;r++){
   auto x=&data[r*n];
   const float a=w.stock(x,n,k); filter(x,expected.data(),n,a);
   for(auto f:fn){
     const float b=(w.*f)(x,n,k);assert(a==b||(isnan(a)&&isnan(b)));
     filter(x,out.data(),n,b);
     for(int i=0;i<n;i++)assert(bit_cast<unsigned>(out[i])==bit_cast<unsigned>(expected[i]));
   }
 }
 for(int mask=0;mask<2;mask++){
   array<vector<double>,6> samples;
   for(int s=0;s<7;s++)for(int q=0;q<6;q++){
      int c=(s+q)%6;auto f=fn[c];double accum=0;
      auto t=chrono::steady_clock::now();
      for(int j=0;j<repeats;j++)for(int r=0;r<rows;r++){
        auto x=&data[r*n];
        float z=(w.*f)(x,n,k);
        if(mask){filter(x,out.data(),n,z);asm volatile("" : : "r"(out.data()) : "memory");}
        accum+=z;
      }
      auto end=chrono::steady_clock::now(); sink=accum;
      samples[c].push_back(chrono::duration<double,micro>(end-t).count()/(rows*repeats));
   }
   for(int c=0;c<6;c++){
      sort(samples[c].begin(),samples[c].end());printf("%s | %d x %d, k=%d | %s | %-18s | %8.3f us/row\n",label.c_str(),rows,n,k,mask?"mask":"cutoff",names[c],samples[c][3]);
   }
 }
}
int main(int argc,char**argv){
 constexpr int n=50257, k=50;
 mt19937 gen(1260815);normal_distribution<float> N;
 vector<float>x(32*n);for(auto &v:x)v=N(gen);
 run("seeded normal",x,n,k,8);
 for(int r=0;r<32;r++)sort(x.data()+r*n,x.data()+(r+1)*n);
 run("sorted ascending",x,n,k,4);
 for(int r=0;r<32;r++)for(int i=0;i<n;i++)x[r*n+i]=(i%4==0 ? 1.f : -2.f);
 run("heavy ties",x,n,k,8);
 Work w(n,k);
 for(int j=0;j<240;j++) {
   int len=128+gen()%(n-127), kk=1+gen()%min(600,len);
   for(int i=0;i<len;i++)x[i]=(j%4==0)?N(gen):float(gen()%65)-32;
   if(j%9==1)for(int i=0;i<min(len,kk+5);i++)x[i]=numeric_limits<float>::quiet_NaN();
   if(j%9==2)x[len-1]=numeric_limits<float>::infinity();
   if(j%9==3)x[len-2]=-numeric_limits<float>::infinity();
   Work control(len,kk);
   auto a=control.stock(x.data(),len,kk);
   for(auto b:{control.cert(x.data(),len,kk),control.guarded(x.data(),len,kk)})
      assert(a==b||(isnan(a)&&isnan(b)));
 }
 puts("240 nonfinite/quantized/random shape controls matched source semantics");
 if(argc>1){
   ifstream f(argv[1],ios::binary|ios::ate);assert(f);
   auto size=f.tellg();assert(size>0&&size%(sizeof(float)*n)==0);f.seekg(0);
   vector<float> data(size/sizeof(float));f.read((char*)data.data(),size);assert(f);
   run("DistilGPT2 logits",data,n,k,max(1,64/(int)(data.size()/n)));
   run("DistilGPT2 last row",vector<float>(data.end()-n,data.end()),n,k,700);
 }
 return 0;
}
