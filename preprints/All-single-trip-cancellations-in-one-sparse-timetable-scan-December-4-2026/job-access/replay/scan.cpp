#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
#include <omp.h>
using V=std::vector<int>;
using Pair=std::pair<int,int>;
constexpr int INF=100000000;
struct Edge {int s,d,t,dep,arr,board,drop;};
struct Query {int o,start,span,wait;};
struct Problem {int ns,nt;std::vector<Edge> edges;std::vector<Query> qs;};
Problem load(std::string f){
 std::ifstream rd(f);int ne,nq;Problem p;
 if(!(rd>>p.ns>>p.nt>>ne>>nq))throw std::runtime_error("header");
 p.edges.resize(ne);p.qs.resize(nq);
 for(auto& [s,d,t,b,a,u,w]:p.edges)if(!(rd>>s>>d>>t>>b>>a>>u>>w))throw std::runtime_error("edge");
 for(auto& [o,s,t,w]:p.qs)if(!(rd>>o>>s>>t>>w))throw std::runtime_error("query");
 return p;
}
auto interval(const Problem& p,const Query& q){
 auto lo=std::lower_bound(p.edges.begin(),p.edges.end(),q.start,[](const Edge& e,int a){return e.dep<a;});
 auto hi=std::upper_bound(lo,p.edges.end(),q.start+q.span,[](int a,const Edge& e){return a<e.dep;});
 return std::pair{lo,hi};
}
V single(const Problem& p,const Query& q,int banned){
 V st(p.ns,INF);
 std::vector<unsigned char> on(p.nt);
 st[q.o]=q.start;
 auto [a,b]=interval(p,q);
 for(;a!=b;++a){
  const Edge& e=*a;
  if(e.t==banned)continue;
  if(e.board && st[e.s]<=e.dep-(e.s==q.o?0:q.wait))on[e.t]=1;
  if(e.drop && on[e.t] && e.arr<=q.start+q.span)st[e.d]=std::min(st[e.d],e.arr);
 }
 return st;
}
struct Witness {V st,keys;};
Witness candidates(const Problem& p,const Query& q){
 V st(p.ns,INF),stop_trip(p.ns,-1),parent(p.nt,-2),keys;
 st[q.o]=q.start;
 auto [a,b]=interval(p,q);
 for(;a!=b;++a){
  const Edge& e=*a;
  if(e.board && parent[e.t]==-2 && st[e.s]<=e.dep-(e.s==q.o?0:q.wait))parent[e.t]=stop_trip[e.s];
  if(e.drop && parent[e.t]!=-2 && e.arr<=q.start+q.span && e.arr<st[e.d]){
    st[e.d]=e.arr;stop_trip[e.d]=e.t;
  }
 }
 std::vector<bool> seen(p.nt);
 for(int k:stop_trip)
  while(k>=0 && !seen[k]){seen[k]=true;keys.push_back(k);k=parent[k];}
 std::sort(keys.begin(),keys.end());
 return {std::move(st),std::move(keys)};
}
struct Sparse {
 int base=INF;
 std::vector<Pair> alt;
 int get(int t) const{
  if(alt.size()<=6){for(auto [k,a]:alt)if(k==t)return a;return base;}
  auto h=std::lower_bound(alt.begin(),alt.end(),t,[](Pair x,int i){return x.first<i;});
  return h!=alt.end() && h->first==t ? h->second:base;
 }
};
struct Result {
 std::vector<Sparse> stops;
 int peak_stop=0,peak_ride=0;
};
Result fast(const Problem& p,const Query& q){
 Result z{std::vector<Sparse>(p.ns)};
 std::vector<V> missing(p.nt); // Empty = nominally unboardable; nonempty always contains this trip.
 z.stops[q.o].base=q.start;
 auto [a,b]=interval(p,q);
 std::vector<Pair> tmp;
 for(;a!=b;++a){
  const Edge& e=*a;
  V& m=missing[e.t];
  const auto& s=z.stops[e.s];
  const int deadline=e.dep-(e.s==q.o?0:q.wait);
  if(e.board && s.base<=deadline){
   if(m.empty()){
     for(auto [k,v]:s.alt)if(k!=e.t && v>deadline)m.push_back(k);
     m.insert(std::lower_bound(m.begin(),m.end(),e.t),e.t);
     z.peak_ride=std::max(z.peak_ride,int(m.size()));
   }else if(m.size()>1){
     std::erase_if(m,[&](int k){return k!=e.t && s.get(k)<=deadline;});
   }
  }
  if(m.empty() || !e.drop || e.arr>q.start+q.span)continue;
  Sparse& r=z.stops[e.d];
  if(e.arr<r.base){
    tmp.clear();
    for(int k:m)tmp.push_back({k,r.get(k)});
    r.alt.swap(tmp);r.base=e.arr;
    z.peak_stop=std::max(z.peak_stop,int(r.alt.size()));
  }else if(!r.alt.empty()){
    if(m.size()==1){
       const int c=m[0];
       if(e.arr==r.base)std::erase_if(r.alt,[&](Pair x){return x.first!=c;});
       else for(auto& [k,v]:r.alt)if(k!=c)v=std::min(v,e.arr);
    }else{
       size_t j=0,w=0;
       for(auto [k,v]:r.alt){
         while(j<m.size()&&m[j]<k)++j;
         int t=j<m.size() && m[j]==k ? v : std::min(v,e.arr);
         if(t>r.base)r.alt[w++]={k,t};
       }
       r.alt.resize(w);
    }
  }
 }
 return z;
}
struct Dense {
 Witness nominal;
 V data;  // stop major, owned cancellation IDs.
 std::vector<std::vector<Pair>> changes;
};
Dense dense_scalar(const Problem& p,const Query& q){
 Dense z{candidates(p,q),{}};
 int m=z.nominal.keys.size();
 z.data.resize(size_t(m)*p.ns);
 V tmp(z.data.size());
 #pragma omp parallel for schedule(static)
 for(int j=0;j<m;++j){
  V v=single(p,q,z.nominal.keys[j]);
  std::copy(v.begin(),v.end(),tmp.begin()+j*p.ns);
 }
 for(int i=0;i<p.ns;++i)for(int j=0;j<m;++j)z.data[i*m+j]=tmp[j*p.ns+i];
 return z;
}
Dense dense_batch(const Problem& p,const Query& q,bool compact=false){
 Dense z{candidates(p,q),{}};
 int m=z.nominal.keys.size();
 if(!compact)z.data.resize(size_t(m)*p.ns);
 V lane(p.nt,-1);
 for(int i=0;i<m;++i)lane[z.nominal.keys[i]]=i;
 auto [first,last]=interval(p,q);
 // Packed groups fit early-arrival labels in cache and share edge reads across lanes.
 constexpr int B=32;
 std::vector<std::vector<std::tuple<int,int,int>>> pieces(compact?(m+B-1)/B:0);
 #pragma omp parallel for schedule(static)
 for(int start=0;start<m;start+=B){
  int width=std::min(m-start,B);
  V st(size_t(B)*p.ns,INF),on(size_t(B)*p.nt,0);
  std::fill_n(st.begin()+q.o*B,B,q.start);
  for(auto a=first;a!=last;++a){
    const Edge& e=*a;
    const int* src=st.data()+e.s*B;
    int* dst=st.data()+e.d*B;
    int* trip=on.data()+e.t*B;
    if(e.board){
      int before=e.dep-(e.s==q.o?0:q.wait);
      #pragma omp simd
      for(int k=0;k<B;++k)trip[k]|=(src[k]<=before);
      int exclude=lane[e.t]-start;
      if(0<=exclude && exclude<width)trip[exclude]=0;
    }
    if(e.drop && e.arr<=q.start+q.span){
      #pragma omp simd
      for(int k=0;k<B;++k)dst[k]=std::min(dst[k],trip[k]?e.arr:INF);
    }
  }
  if(!compact){
   for(int i=0;i<p.ns;++i)std::copy_n(st.data()+i*B,width,z.data.data()+i*m+start);
  }else{
   auto& group=pieces[start/B];
   for(int i=0;i<p.ns;++i)for(int j=0;j<width;++j)if(st[i*B+j]!=z.nominal.st[i])
       group.push_back({i,z.nominal.keys[start+j],st[i*B+j]});
  }
 }
 if(compact){
  z.changes.resize(p.ns);
  for(const auto& group:pieces)for(auto [i,k,v]:group)z.changes[i].push_back({k,v});
 }
 return z;
}
struct Routes {
 struct Board {int dep,t,pos;};
 std::vector<std::vector<int>> sequence;
 std::vector<std::vector<Board>> enter;
 Routes(const Problem& p):sequence(p.nt),enter(p.ns){
  for(int j=0;j<int(p.edges.size());++j){
   const auto& e=p.edges[j];
   if(e.board)enter[e.s].push_back({e.dep,e.t,int(sequence[e.t].size())});
   sequence[e.t].push_back(j);
  }
 }
 V query(const Problem& p,const Query& q,int ban)const{
  V st(p.ns,INF),first(p.nt,INF);
  std::priority_queue<Pair,std::vector<Pair>,std::greater<Pair>> todo;
  st[q.o]=q.start;todo.push({q.start,q.o});
  const int end=q.start+q.span;
  while(!todo.empty()){
    auto [a,u]=todo.top();todo.pop();
    if(st[u]!=a)continue;
    int x=a+(u==q.o?0:q.wait);
    auto it=std::lower_bound(enter[u].begin(),enter[u].end(),x,[](Board e,int x){return e.dep<x;});
    for(;it!=enter[u].end()&&it->dep<=end;++it){
      auto [dep,t,k]=*it;
      if(t==ban || k>=first[t])continue;
      int old=first[t];first[t]=k;
      const auto& line=sequence[t];
      for(int j=k;j<std::min<int>(old,line.size());++j){
        const auto& e=p.edges[line[j]];
        if(e.arr>end)break;
        if(e.drop && e.arr<st[e.d]){st[e.d]=e.arr;todo.push({e.arr,e.d});}
      }
    }
  }
  return st;
 }
};
Dense indexed(const Problem& p,const Routes& r,const Query& q){
 Dense z{candidates(p,q),{}};
 int m=z.nominal.keys.size();
 z.data.resize(size_t(m)*p.ns);
 V tmp(z.data.size());
 #pragma omp parallel for schedule(static)
 for(int j=0;j<m;++j){
   V v=r.query(p,q,z.nominal.keys[j]);
   std::copy(v.begin(),v.end(),tmp.begin()+j*p.ns);
 }
 for(int i=0;i<p.ns;++i)for(int j=0;j<m;++j)z.data[i*m+j]=tmp[j*p.ns+i];
 return z;
}
void equal(const Result& s,const Dense& d){
 const V& keys=d.nominal.keys;int m=keys.size();
 for(int i=0;i<int(s.stops.size());++i){
   const auto& f=s.stops[i];
   if(f.base!=d.nominal.st[i])throw std::runtime_error("nominal mismatch");
   for(auto [k,_]:f.alt)if(!std::binary_search(keys.begin(),keys.end(),k))throw std::runtime_error("missed a candidate");
   if(!d.changes.empty()){
     if(f.alt!=d.changes[i])throw std::runtime_error("compact mismatch");
   }else for(int j=0;j<m;++j)if(f.get(keys[j])!=d.data[i*m+j])throw std::runtime_error("cancellation mismatch");
 }
}
void small_test(){
 std::mt19937 gen(721481);
 for(int rep=0;rep<420;++rep){
   Problem p{2+int(gen()%16),1+int(gen()%25),{},{}};
   struct Stop {int t,u,b,d;};
   for(int j=0;j<p.nt;++j){
     std::vector<Stop> line;
     int n=2+gen()%8,k=1000+gen()%80;
     for(int i=0;i<n;++i){
        line.push_back({k,int(gen()%p.ns),int(gen()%4>0),int(gen()%4>0)});
        k+=gen()%16;
     }
     for(int i=1;i<n;++i)
        p.edges.push_back({line[i-1].u,line[i].u,j,line[i-1].t,line[i].t,line[i-1].b,line[i].d});
   }
   std::stable_sort(p.edges.begin(),p.edges.end(),[](Edge a,Edge b){return a.dep<b.dep;});
   Query q{int(gen()%p.ns),1000,70+int(gen()%90),1+int(gen()%22)};
   auto z=fast(p,q);Routes r(p);
   auto ds=dense_scalar(p,q),db=dense_batch(p,q),di=indexed(p,r,q);
   equal(z,ds);equal(z,db);equal(z,di);equal(z,dense_batch(p,q,true));
   assert(r.query(p,q,-1)==ds.nominal.st);
   for(int t=0;t<p.nt;++t){
     auto d=single(p,q,t);
     assert(d==r.query(p,q,t));
     for(int s=0;s<p.ns;++s)assert(z.stops[s].get(t)==d[s]);
   }
 }
 std::cout<<"420 generated timetables, all labels, independent trip-index router and both scan controls passed\n";
}
int main(int argc,char** argv){
 if(argc<3)return 2;
 omp_set_dynamic(0);omp_set_num_threads(std::stoi(argv[1]));
 if(std::string(argv[2])=="test"){small_test();return 0;}
 if(std::string(argv[2])=="full"){
    if(argc<4)return 2;
    Problem p=load(argv[3]);Query q=p.qs.at(0);Result z=fast(p,q);
    #pragma omp parallel for schedule(static)
    for(int j=0;j<p.nt;++j){
      auto a=single(p,q,j);
      for(int i=0;i<p.ns;++i)if(z.stops[i].get(j)!=a[i]){
        std::cerr<<"all-scenario disagreement "<<i<<" "<<j<<"\n";std::abort();
      }
    }
    std::cout<<"Independent full scan of "<<p.nt<<" scenarios x "<<p.ns<<" stops: "
             <<1ull*p.nt*p.ns<<" exact matches\n";
    return 0;
 }
 Problem p=load(argv[2]);Routes r(p);
 const int reps=argc>3?std::stoi(argv[3]):3;
 std::array<double,5> total{};
 unsigned long long implied=0, checked=0;
 for(int i=0;i<int(p.qs.size());++i){
   const auto& q=p.qs[i];
   std::array<std::vector<double>,5> ms;
   Result s;std::array<Dense,4> z;
   for(int k=0;k<reps;++k)for(int j=0;j<5;++j){
      const int m=(k+j)%5;
      using C=std::chrono::steady_clock;
      auto a=C::now();
      if(m==0)s=fast(p,q);
      else if(m==1)z[0]=dense_scalar(p,q);
      else if(m==2)z[1]=dense_batch(p,q);
      else if(m==3)z[2]=indexed(p,r,q);
      else z[3]=dense_batch(p,q,true);
      auto b=C::now();
      ms[m].push_back(std::chrono::duration<double,std::milli>(b-a).count());
   }
   for(const auto& a:z)equal(s,a);
   assert(r.query(p,q,-1)==z[0].nominal.st);
   for(int c:z[0].nominal.keys)assert(c<p.nt);
   implied+=1ull*p.ns*p.nt; checked+=1ull*p.ns*z[0].nominal.keys.size();
   int reach=0,changed=0,cut45=0,maxlist=0;size_t sparse=0;
   for(const auto& f:s.stops){
      reach+=f.base<INF;changed+=!f.alt.empty();
      int worst=f.base;for(auto [_,v]:f.alt)worst=std::max(worst,v);
      cut45+=f.base<=q.start+2700 && worst>q.start+2700;
      maxlist=std::max(maxlist,int(f.alt.size()));sparse+=f.alt.size();
   }
   std::cout<<"q "<<i<<" origin "<<q.o<<" start "<<q.start<<" reachable "<<reach<<" changed "<<changed<<" fragile45 "<<cut45
            <<" keys "<<z[0].nominal.keys.size()<<" sparse "<<sparse<<" max "<<maxlist
            <<" peak stop/ride "<<s.peak_stop<<"/"<<s.peak_ride<<" ms (sparse scalar batch index compact-batch):";
   for(int m=0;m<5;++m){
     std::sort(ms[m].begin(),ms[m].end());
     double t=ms[m][reps/2];total[m]+=t;std::cout<<" "<<std::setprecision(8)<<t;
   }
   std::cout<<"\n";
 }
 std::cout<<"nstop "<<p.ns<<" ntrip "<<p.nt<<" edges "<<p.edges.size()<<" cancellation-stop entries covered "<<implied<<" direct comparisons "<<checked<<"\n";
 std::cout<<"total ms:";for(double t:total)std::cout<<" "<<std::setprecision(8)<<t;std::cout<<"\n";
}

