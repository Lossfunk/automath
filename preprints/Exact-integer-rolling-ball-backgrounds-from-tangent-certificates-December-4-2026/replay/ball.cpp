#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using ll=long long;
using I=std::vector<int>;
int sq(int x){return x*x;}
int ceilroot(int x){
 int z=int(std::sqrt(x));
 while(z*z<x)++z;
 while(z && (z-1)*(z-1)>=x)--z;
 return z;
}
int coordgap(int a,int lo,int hi){return std::max(0,std::max(lo-a,a-hi));}
struct Image { int h,w; I a; };
Image load(const std::string& fn){
 std::ifstream f(fn,std::ios::binary); Image a{};
 f.read(reinterpret_cast<char*>(&a.h),4);f.read(reinterpret_cast<char*>(&a.w),4);
 if(!f||a.h<1||a.w<1||a.h>4096||a.w>4096)throw std::runtime_error("invalid dimensions");
 std::vector<uint16_t> b(size_t(a.h)*a.w);
 f.read(reinterpret_cast<char*>(b.data()),2*b.size()); if(!f)throw std::runtime_error("invalid input");
 a.a.assign(b.begin(),b.end());return a;
}
struct Ball {
 int r,t;
 I k,w;
 Ball(int r):r(r),t(r*r),k(t+1),w(r+1) {
  for(int d=0;d<=t;++d) k[d]=r-ceilroot(t-d);
  for(int dy=0;dy<=r;++dy){int Z=t-sq(dy);w[dy]=int(std::sqrt(Z));}
 }
};
inline int direct_pixel(const Image& a,const Ball& b,int y,int x){
 int best=a.a[y*a.w+x];
 for(int z=std::max(y-b.r,0);z<std::min(y+b.r+1,a.h);++z){
   int dy=std::abs(y-z),start=std::max(0,x-b.w[dy]),stop=std::min(a.w-1,x+b.w[dy]);
   const int* row=a.a.data()+z*a.w;
   const int* kernel=b.k.data()+sq(dy);
   for(int u=start;u<=stop;++u)best=std::min(best,row[u]+kernel[sq(u-x)]);
 }
 return best;
}
I direct(const Image& img,const Ball& b){
 I res(img.a.size());
 #pragma omp parallel for schedule(static)
 for(int y=0;y<img.h;++y)for(int x=0;x<img.w;++x)res[y*img.w+x]=direct_pixel(img,b,y,x);
 return res;
}
// Compare integer a minus sqrt(A) to integer b minus sqrt(B), exactly.
int sign(ll a){return (a>0)-(a<0);}
int surd(int a,int b,int A,int B) {
 if(a<b)return -surd(b,a,B,A);
 if(a==b)return sign(B-A);
 ll d=a-b, e=ll(A)-B-d*d;
 if(e<0)return 1;
 return -sign(e*e-4*d*d*B);
}
void dcline(I& best,const int* row,const I& k,int q,int stride,int l,int h,int a,int b) {
 if(l>h)return;
 int m=(l+h)/2, lo=std::max(a,m-q),hi=std::min(b,m+q), id=lo;
 assert(lo<=hi);
 int s=row[lo]*stride+k[std::abs(lo-m)];
 for(int j=lo+1;j<=hi;++j){
   int curr=row[j]*stride+k[std::abs(j-m)];
   if(curr<s){s=curr;id=j;}
 }
 best[m]=std::min(best[m],s/stride);
 dcline(best,row,k,q,stride,l,m-1,a,id);
 dcline(best,row,k,q,stride,m+1,h,id,b);
}
I monotone(const Image& img,const Ball& b){
 const int s=b.r+1;
 std::vector<I> k(s);
 for(int dy=0;dy<=b.r;++dy){
   int n=b.w[dy]+1, A=b.t-sq(dy);
   I idx(n);std::iota(idx.begin(),idx.end(),0);
   auto diff=[&](int i,int j){int u=A-sq(i),v=A-sq(j);return surd(ceilroot(u),ceilroot(v),u,v);};
   std::sort(idx.begin(),idx.end(),[&](int i,int j){return diff(i,j)<0;});
   k[dy].resize(n);
   int rank=0;
   for(int h=0;h<n;++h){
      if(h && diff(idx[h-1],idx[h]))++rank;
      k[dy][idx[h]]=b.k[sq(dy)+sq(idx[h])]*s+rank;
   }
 }
 I res(img.a.size());
 #pragma omp parallel for schedule(static)
 for(int y=0;y<img.h;++y){
   I best(img.a.begin()+y*img.w,img.a.begin()+(y+1)*img.w);
   for(int z=std::max(0,y-b.r);z<std::min(img.h,y+b.r+1);++z){
      int d=std::abs(z-y);
      dcline(best,img.a.data()+z*img.w,k[d],b.w[d],s,0,img.w-1,0,img.w-1);
   }
   std::copy(best.begin(),best.end(),res.begin()+y*img.w);
 }
 return res;
}
constexpr int INF=INT32_MAX/4;
struct Region {int y0,y1,x0,x1,low;std::array<int,2> ch{{-1,-1}};};
struct Spatial {
 const Image& im;const Ball& b;std::vector<Region> a;
 Spatial(const Image& im,const Ball& b):im(im),b(b){split(0,im.h-1,0,im.w-1);}
 int split(int y0,int y1,int x0,int x1){
   int id=a.size();a.push_back({y0,y1,x0,x1,65535});
   if(std::max(y1-y0,x1-x0)<5){
     for(int y=y0;y<=y1;++y)for(int x=x0;x<=x1;++x)
       a[id].low=std::min(a[id].low,im.a[y*im.w+x]);
   }else{
     int p,q;
     if(y1-y0>=x1-x0){int m=(y0+y1)/2;p=split(y0,m,x0,x1);q=split(m+1,y1,x0,x1);}
     else {int m=(x0+x1)/2;p=split(y0,y1,x0,m);q=split(y0,y1,m+1,x1);}
     a[id].ch={p,q};a[id].low=std::min(a[p].low,a[q].low);
   }
   return id;
 }
 int lower(int id,int y,int x) const{
   const Region& r=a[id];
   int d=sq(coordgap(y,r.y0,r.y1))+sq(coordgap(x,r.x0,r.x1));
   return d>b.t ? INF : r.low+b.k[d];
 }
 void search(int id,int y,int x,int low,int& best) const{
   if(low>=best) return;
   const Region& r=a[id];
   if(r.ch[0]<0){
     for(int i=r.y0;i<=r.y1;++i) for(int j=r.x0;j<=r.x1;++j){
       int d=sq(i-y)+sq(j-x);
       if(d<=b.t)best=std::min(best,im.a[i*im.w+j]+b.k[d]);
     }
   }else{
     int i=r.ch[0],j=r.ch[1],L=lower(i,y,x),R=lower(j,y,x);
     if(L>R){std::swap(i,j);std::swap(L,R);}
     search(i,y,x,L,best);search(j,y,x,R,best);
   }
 }
};
int floordiv(int a,int b){int q=a/b;return q-(a%b<0);}
struct Trace {I centers,first,input; explicit Trace(int n):centers(n),first(n),input(n){}};
void edt(const int* in,int* out,int* witness,int n,Trace& tmp){
  auto* p=tmp.centers.data();
  auto* q=tmp.first.data();
  int k=0;p[0]=0;q[0]=-INF;
  for(int i=1;i<n;++i){
    int z;
    for(;;){
      int j=p[k];
      z=floordiv((in[i]+sq(i))-(in[j]+sq(j)),2*(i-j))+1;
      if(z<=q[k]){assert(k>0);--k;}else break;
    }
    p[++k]=i;q[k]=z;
  }
  int N=k;k=0;
  for(int i=0;i<n;++i){
    while(k<N && q[k+1]<=i)++k;
    int j=p[k];out[i]=in[j]+sq(i-j);witness[i]=j;
  }
}
void tangent(const Image& im,const Ball& b,int m,I& LB,I& UB) {
  I hor(im.a.size()),src(im.a.size());
  const int shift=sq(b.r-m),s=2*m;
  #pragma omp parallel
  {
    Trace tmp(std::max(im.h,im.w));
    I line(im.h),who(im.h);
    #pragma omp for schedule(static)
    for(int y=0;y<im.h;++y){
      int j=y*im.w;
      for(int x=0;x<im.w;++x)tmp.input[x]=s*im.a[j+x];
      edt(tmp.input.data(),hor.data()+j,src.data()+j,im.w,tmp);
    }
    #pragma omp for schedule(static)
    for(int x=0;x<im.w;++x){
      for(int y=0;y<im.h;++y)tmp.input[y]=hor[y*im.w+x];
      edt(tmp.input.data(),line.data(),who.data(),im.h,tmp);
      for(int y=0;y<im.h;++y){
        int j=y*im.w+x;
        if(LB[j]==UB[j])continue;
        int q=who[y],i=src[q*im.w+x];
        LB[j]=std::max(LB[j],floordiv(line[y]-shift,s));
        int d=sq(y-q)+sq(x-i);
        if(d<=b.t)UB[j]=std::min(UB[j],im.a[q*im.w+i]+b.k[d]);
        assert(LB[j]<=UB[j]);
      }
    }
  }
}
struct Answer {I counts,work;};
Answer solve(const Image& im,const Ball& b,int passes){
 I a=im.a,l(im.a.size()),cnt;
 const int global=*std::min_element(im.a.begin(),im.a.end());
 std::fill(l.begin(),l.end(),global);
 int mass=im.a.size();
 for(int m : {b.r,7*b.r/8,3*b.r/4,b.r/2}){
   if(passes--<=0||m<=0)break;
   tangent(im,b,m,l,a);
   int todo=0;for(int i=0;i<mass;++i)todo+=(a[i]!=l[i]);
   cnt.push_back(todo);
   if(todo==0) return {std::move(a),std::move(cnt)};
 }
 Spatial tree(im,b);
 #pragma omp parallel for schedule(static)
 for(int y=0;y<im.h;++y)for(int x=0;x<im.w;++x){
   int i=y*im.w+x;
   if(l[i]<a[i])tree.search(0,y,x,tree.lower(0,y,x),a[i]);
 }
 return {std::move(a),std::move(cnt)};
}
void check_random(){
 std::mt19937 g(76628);
 for(int rep=0;rep<250;++rep){
   int h=1+g()%38,w=1+g()%37,r=1+g()%43;
   Image im{h,w,I(h*w)};
   for(auto& x:im.a) x=g()%(rep%3==0?5:rep%3==1?65536:260);
   I a=direct(im,Ball(r));
   if(a!=monotone(im,Ball(r))||a!=solve(im,Ball(r),0).counts||a!=solve(im,Ball(r),4).counts)
       throw std::runtime_error("random mismatch");
 }
 // Independent checks of integer min-envelope and site on random short arrays.
 for(int rep=0;rep<1000;++rep){
   int n=1+g()%81;Trace t(n);I f(n),d(n),wit(n);
   for(int& x:f)x=int(g()%5000)-2400;
   edt(f.data(),d.data(),wit.data(),n,t);
   for(int j=0;j<n;++j){int a=INF;
     for(int i=0;i<n;++i)a=std::min(a,f[i]+sq(i-j));
     assert(a==d[j] && a==f[wit[j]]+sq(wit[j]-j));
   }
 }
 std::cout<<"250 exact random images; 1000 envelope panels passed\n";
}
int main(int argc,char**argv){
 if(argc<3)return 2;
 omp_set_dynamic(0);omp_set_num_threads(std::stoi(argv[1]));
 if(std::string(argv[2])=="test"){check_random();return 0;}
 if(argc!=6)return 2;
 auto im=load(argv[2]);
 int r=std::stoi(argv[3]);if(r<1||r>512)return 2;
 const int n=std::stoi(argv[4]);if(n<1||n>15)return 2;
 std::vector<double> times[5];
 Answer v;
 I expected; I lasttodo[5];
 for(int k=0;k<n;++k)for(int h=0;h<5;++h){
   int mode=(k+h)%5;using C=std::chrono::steady_clock;
   auto t=C::now();
   if(mode==0)v={direct(im,Ball(r)),{}};
   else if(mode==1)v={monotone(im,Ball(r)),{}};
   else v=solve(im,Ball(r),mode==2?0:mode==3?1:4);
   auto e=C::now();
   if(expected.empty())expected=v.counts;
   else if(expected!=v.counts)throw std::runtime_error("native mismatch");
   times[mode].push_back(std::chrono::duration<double,std::milli>(e-t).count());
   lasttodo[mode]=v.work;
 }
 std::vector<uint16_t> out(expected.begin(),expected.end());
 std::ofstream o(argv[5],std::ios::binary);
 o.write(reinterpret_cast<const char*>(out.data()),out.size()*2);
 std::cout<<argv[2]<<" r="<<r<<" n="<<expected.size()<<" ms (scan, row, tree, 1 tangent, 4 tangents): ";
 for(auto& t:times){std::sort(t.begin(),t.end());std::cout<<std::setprecision(7)<<t[n/2]<<" ";}
 std::cout<<"unresolved ";for(auto x:lasttodo[4])std::cout<<x<<" ";std::cout<<"\n";
}
