#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr double INF=1e30;
uint64_t mix(uint64_t x) {x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}
struct Row{int set,x;};
struct Data{
 int k,S,U,vstart,tstart,N; vector<Row> a; vector<int> time,prev,last,next; vector<double> w,z; vector<array<double,3>> forecasts;
 Data(string name){
 ifstream f(name+".bin",ios::binary);
 int h[6];f.read((char*)h,sizeof(h));k=h[0];S=h[1];U=h[2];vstart=h[3];tstart=h[4];N=h[5];a.resize(N);
 f.read((char*)a.data(),sizeof(Row)*N); assert(f);
 time.resize(N);prev.resize(N);next.resize(N);last.assign(U,-1);
 vector<int> T(S,0);w.resize(N+1);z.resize(N+1);
 for(int t=1;t<=N;t++){w[t]=pow(t+10,-1.8)*exp(-(double)t/670);z[t]=z[t-1]+w[t];}
 for(int i=0;i<N;i++){auto [s,x]=a[i];time[i]=++T[s];prev[i]=last[x];last[x]=i;}
 fill(last.begin(),last.end(),-1);
 for(int i=N-1;i>=0;i--){auto [s,x]=a[i];next[i]=last[x];last[x]=i;}
 forecasts.resize(N);
 vector<double> ema(U,0);
 vector<int> c(U,0);
 for(int i=0;i<N;i++){
   const auto [s,x]=a[i];const int t=time[i];c[x]++;
   if(prev[i]>=0){
    const double v=log((double)(t-time[prev[i]]));
    ema[x]=(c[x]==2)?v:.65*ema[x]+.35*v;
   }
   const double pop=t+(double)t/c[x];
   // Causal PLECO: the upstream weight array is zero-indexed, first element w[1].
   // Ages >= 32768 have exponentially negligible weight and are skipped.
   double mass=0;
   for(int j=i;j>=0&&t-time[j]<32768;j=prev[j])mass+=w[t-time[j]+1];
   const double pleco=mass>0?t-1+z[t]/mass:INF;
   const double E=t+(c[x]>1?min((double)t,exp(ema[x])):t);
   forecasts[i]={round(pleco),round(E),round(pop)};
 }
 }
};
struct Page{int id=-1,at=-1,n=0;double hint=-1;bool mark=false,guard=false,old=false;};
struct Hole{int e=-1;double h=-1;}; // e<0 means random mode or no hole
struct Bucket{
 vector<Page> p;int fill=0,unmarked=0,left=0,tokens=0;uint64_t random=0;
 vector<int> guardHits; // populated only in diagnostic paths
 Bucket(int k,uint64_t seed):p(k),random(seed){}
 int rng(int n){random=mix(random);return random%n;}
};
struct Config{string name;int model=0;int W=0;int param=0;int budget=10;};
struct Stat{long long m=0,n=0,v=0,vn=0,call=0,ab=0,abn=0,tcall=0;vector<int> misswin,allwin;};
bool marked_mode(const string &s){return s=="ours_exact"||s=="ours"||s=="erasure"||s=="pmarker"||s=="marker";}
Stat bench(const Data &D,const Config &C,int seed){
 const int k=D.k;

 vector<Bucket> B;B.reserve(D.S);for(int i=0;i<D.S;i++)B.emplace_back(k,mix(seed*12309411ULL+i));
 vector<int> where(D.U,-1), seen(D.U,-1), hits(D.U,0), gEpoch(D.U,-1);
 vector<Hole> holes(D.U);vector<int> phase(D.S,0);
 int quota=1;for(int j=k;j>=2;j/=2)quota++;
 Stat o;o.misswin.resize((D.N-D.tstart+9999)/10000);o.allwin=o.misswin;
 const bool mm=marked_mode(C.name), gg=C.name=="guard", active=C.name=="active";
 const bool non=C.name=="lru"||C.name=="lfu"||C.name=="srrip"||C.name=="belady"||C.name=="marker";
 for(int i=0;i<D.N;i++){
  auto [s,x]=D.a[i];auto &b=B[s];int t=D.time[i];int j=where[x];bool hit=j>=0;
  int ret=-1;bool needsGuard=false;
  const bool mask=mix((uint64_t)i+seed*12379489127ull)%100<static_cast<unsigned>(C.budget);
  if(active&&(i==D.vstart||i==D.tstart))for(auto &bb:B)bb.tokens=0;
  if(active&&mask)b.tokens++;
  if(gg&&b.fill==k&&!hit&&b.left==0){
   b.left=k;phase[s]++;
   for(auto &u:b.p){u.old=true;u.guard=false;}
  }
  if(mm&&b.fill==k&&!hit&&b.unmarked==0){
   b.unmarked=k;phase[s]++;
   for(auto &u:b.p)u.mark=false;
  }
  bool retry=false;
  if(mm){
    if(!hit&&b.fill==k){
      const bool stale=gEpoch[x]==phase[s];
      const Hole h=holes[x];
      if(C.name=="ours"&&stale&&h.e>=0&&h.h>=0&&abs(h.h-t)>C.W&&h.e+1<quota){retry=true;ret=h.e+1;}
      if(C.name=="pmarker"&&stale&&h.e>=0&&h.e+1<quota){retry=true;ret=h.e+1;}
      if(!stale&&C.name!="marker"){retry=true;ret=0;}
    }
  }
  if(hit){
   if(mm&&!b.p[j].mark)b.unmarked--;
   if(gg&&b.p[j].old)b.left--;
  }else if(b.fill<k){
   j=b.fill++;
  }else{
   if(gg&&gEpoch[x]==phase[s])needsGuard=true;
   int n=0;array<int,1024> cand,randcand;
   assert(k<=1024);
   for(int l=0;l<k;l++){
    const auto &u=b.p[l];
    if(mm&&u.mark)continue;
    if(gg && (needsGuard?!u.old:u.guard))continue;
    cand[n++]=l;
   }
   assert(n>0);
   auto oldest=[&](const array<int,1024>& list,int len){int a=list[0];for(int c=1;c<len;c++)if(b.p[list[c]].at<b.p[a].at)a=list[c];return a;};
   if((mm&&!retry)||(gg&&needsGuard)){j=cand[b.rng(n)];ret=-1;}
   else if(C.name=="srrip"){
    while(true){
     bool found=false;for(int q=0;q<n;q++)if(b.p[cand[q]].n==3){j=cand[q];found=true;break;}
     if(found)break;
     for(int q=0;q<n;q++)b.p[cand[q]].n++;
    }
   }else if(C.name=="lfu"){
    j=cand[0];
    auto f=[&](int a){const Page &u=b.p[a];return hits[u.id]*1.0/max(1,t-D.time[u.at]+C.param);};
    for(int c=1;c<n;c++)if(f(cand[c])<f(j)||(f(cand[c])==f(j)&&b.p[cand[c]].at<b.p[j].at))j=cand[c];
   }else if(C.name=="lru"){j=oldest(cand,n);}
   else if(C.name=="belady"){
    j=cand[0];auto f=[&](int a){int v=D.next[b.p[a].at];return v<0?D.N:v;};
    for(int q=1;q<n;q++)if(f(cand[q])>f(j))j=cand[q];
   }else if(active){
    j=oldest(cand,n);
    double best=-1;
    int nq=min(n,min(C.param,b.tokens));
    for(int z=0;z<nq;z++){
      int q=z+b.rng(n-z);swap(cand[z],cand[q]);int hidx=cand[z];const auto& u=b.p[hidx];
      // Same scoring input as passive (last access history), used at a later decision.
      double h=D.forecasts[u.at][C.model];
      if(h>best){j=hidx;best=h;}
    }
    b.tokens-=nq;o.call+=nq;if(i>=D.tstart)o.tcall+=nq;
   }else{
    j=-1;double best=-1;
    for(int q=0;q<n;q++){
      int l=cand[q];double h=b.p[l].hint;
      if(h>=0&&(h>best||(h==best&&(j<0||b.p[l].id>b.p[j].id)))){j=l;best=h;}
    }
    // For Guard and Blind, compare both LRU fallback and missing-first.
    if(C.param==1&&!mm){int nm=0;for(int q=0;q<n;q++)if(b.p[cand[q]].hint<0)randcand[nm++]=cand[q];if(nm)j=oldest(randcand,nm);}
    if(j<0){j=(mm&&C.name!="erasure")?cand[b.rng(n)]:oldest(cand,n);ret=-1;}
   }
   auto &u=b.p[j];
   where[u.id]=-1;
   if(mm){assert(!u.mark);b.unmarked--;holes[u.id]={ret,ret<0?-1:u.hint};gEpoch[u.id]=phase[s];}
   if(gg){gEpoch[u.id]=phase[s];if(u.old)b.left--;}
   const bool retainGuard=gg&&needsGuard;
   b.p[j]=Page{};b.p[j].guard=retainGuard;
  }
  if(!hit&&C.name=="srrip")b.p[j].n=2;
  if(hit&&C.name=="srrip")b.p[j].n=0;
  auto &u=b.p[j];
  u.mark=true;u.old=false;u.at=i;u.id=x;where[x]=j;hits[x]++;
  double h=-1;
  if(!non&&!active&&mask){
    h=(C.name=="oracle"||C.name=="ours_exact")?(D.next[i]<0?INF:D.time[D.next[i]]):D.forecasts[i][C.model];
    o.call++;
    if(i>=D.tstart){
      o.tcall++;int nxt=D.next[i];if(C.name=="ours"){o.abn++;o.ab+=nxt<0? h<INF/2 : abs(h-D.time[nxt])>C.W;}
    }
  }
  u.hint=h;
  if(i>=D.tstart){o.m+=!hit;o.n++;int w=(i-D.tstart)/10000;o.misswin[w]+=!hit;o.allwin[w]++;}
  else if(i>=D.vstart){o.v+=!hit;o.vn++;}
 }
 return o;
}
int main(int argc,char**argv){
 assert(argc>=2);Data D(argv[1]);vector<Config>C;
 auto add=[&](string s,int m=0,int w=0,int p=0,int b=10){C.push_back({s,m,w,p,b});};
 add("lru");add("srrip");add("marker");add("lfu",0,0,8);add("lfu",0,0,64);add("lfu",0,0,512);add("belady");
 for(int m=0;m<3;m++){
   for(int w:{0,1,4,16,64,256})add("ours",m,w);
   add("erasure",m);add("pmarker",m);
   for(int j:{0,1}){add("guard",m,0,j);add("blind",m,0,j);add("guard",m,0,j,100);}
   for(int j:{1,2,4})add("active",m,0,j);
 }
 add("ours_exact",0,0,0,10);add("ours_exact",0,0,0,100);
 add("oracle",0,0,0,10);add("oracle",0,0,0,100);
 cout<<"policy,model,W,param,budget,seed,validation_misses,validation_n,test_misses,test_n,calls,test_calls,outsideW,present,miss_windows,window_sizes\n";
 for(const auto &c:C){
  if(argc>=3&&string(argv[2])!=c.name)continue;
  const int count=(c.name=="lru"||c.name=="lfu"||c.name=="srrip"||c.name=="belady")?1:5;
  for(int j=1;j<=count;j++){
   const auto o=bench(D,c,j);
   cout<<c.name<<','<<c.model<<','<<c.W<<','<<c.param<<','<<c.budget<<','<<j<<','<<o.v<<','<<o.vn<<','<<o.m<<','<<o.n<<','<<o.call<<','<<o.tcall<<','<<o.ab<<','<<o.abn<<',';
   for(int x:o.misswin)cout<<x<<';';cout<<',';
   for(int x:o.allwin)cout<<x<<';';cout<<'\n';
  }
 }
}
