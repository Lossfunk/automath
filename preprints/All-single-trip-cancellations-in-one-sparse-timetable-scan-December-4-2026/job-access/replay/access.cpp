#define main original_main
#include "with_access.cpp"
#undef main
using W=std::vector<long long>;
struct Block {std::string id;int w,mask;std::vector<Pair> e;};
struct Walk {V times; std::vector<std::vector<Pair>> ingress; std::vector<Block> blocks;};
Walk parse(const std::string& f){
 std::ifstream in(f);int nb,no,nt;
 if(!(in>>nb>>no>>nt))throw std::runtime_error("walk header");
 Walk w{V(nt),std::vector<std::vector<Pair>>(no),std::vector<Block>(nb)};
 for(int& t:w.times)in>>t;
 for(auto& pairs:w.ingress){
  std::string origin;int len;
  in>>origin>>len;pairs.resize(len);
  for(auto& [j,c]:pairs)in>>j>>c;
 }
 for(auto& b:w.blocks){
  int l;in>>b.id>>b.w>>b.mask>>l;
  b.e.resize(l);
  for(auto& [s,c]:b.e)in>>s>>c;
  std::sort(b.e.begin(),b.e.end(),[](auto a,auto b){return a.second<b.second;});
 }
 if(!in)throw std::runtime_error("walk body");
 return w;
}
struct Rec {
 V good;std::vector<V> fail;V temp;
 explicit Rec(int n):good(n),fail(n){}
 void add(const Walk& w,const std::vector<Sparse>& s,int o,int end){
  for(int i=0;i<int(w.blocks.size());++i){
   const auto& b=w.blocks[i];
   if((b.mask>>o)&1){++good[i];continue;}
   bool reachable=false;
   for(auto [j,c]:b.e){
    int deadline=end-c;
    const auto& p=s[j];
    if(p.base>deadline)continue;
    if(!reachable){
      temp.clear();for(auto [k,v]:p.alt)if(v>deadline)temp.push_back(k);
      reachable=true;
    }else std::erase_if(temp,[&](int k){return p.get(k)<=deadline;});
    if(temp.empty())break;
   }
   if(reachable){
     ++good[i];fail[i].insert(fail[i].end(),temp.begin(),temp.end());
   }
  }
 }
 std::pair<long long,W> output(const Walk& w,int q,int nt){
  W loss(nt);long long nom=0;
  for(int j=0;j<int(good.size());++j)if(good[j]>=q){
    nom+=w.blocks[j].w;
    auto& f=fail[j];
    if(int(f.size())<=good[j]-q)continue;
    std::sort(f.begin(),f.end());
    for(int i=0,r;i<int(f.size());i=r){
       for(r=i+1;r<int(f.size())&&f[r]==f[i];++r){}
       if(r-i>good[j]-q)loss[f[i]]+=w.blocks[j].w;
    }
  }
  return {nom,loss};
 }
};
std::vector<Query> queries(const Problem& p,const Walk& w,int o){
 V src(4);for(int i=0;i<4;++i)src[i]=p.qs.at(i).o;
 std::vector<Query> qs;
 for(int t:w.times)qs.push_back({src[o],t,2699,120,w.ingress[o]});
 return qs;
}
struct Check {std::pair<long long,W> answer;std::pair<long long,W> stop;};
Check result(const Problem& p,const Walk& w,int o,int q,int mode,bool getstop=false){
 Rec r(w.blocks.size()), stop(p.ns);
 for(const auto& query:queries(p,w,o)){
  std::vector<Sparse> s;
  if(!mode)s=fast(p,query).stops;
  else {
   Dense d=dense_batch(p,query,true);
   s.resize(p.ns);
   for(int i=0;i<p.ns;++i)s[i]={d.nominal.st[i],std::move(d.changes[i])};
  }
  const int end=query.start+query.span;
  r.add(w,s,o,end);
  if(getstop)for(int i=0;i<p.ns;++i)if(s[i].base<=end){
     ++stop.good[i];for(auto [k,v]:s[i].alt)if(v>end)stop.fail[i].push_back(k);
  }
 }
 auto got=r.output(w,q,p.nt);
 if(!getstop)return {std::move(got),{}};
 Walk unit;
 unit.blocks.resize(p.ns);
 for(auto& b:unit.blocks)b.w=1;
 return {std::move(got),stop.output(unit,q,p.nt)};
}
long long brutewalk(const Problem& p,const Walk& w,int o,int q,int failed){
 V good(w.blocks.size());
 for(const auto& ask:queries(p,w,o)){
   V arr=single(p,ask,failed);
   int end=ask.start+ask.span;
   for(int i=0;i<int(w.blocks.size());++i){
    const auto& b=w.blocks[i];
    if((b.mask>>o)&1){++good[i];continue;}
    for(auto [j,c]:b.e)if(arr[j]+c<=end){++good[i];break;}
   }
 }
 long long j=0;
 for(int i=0;i<int(w.blocks.size());++i)if(good[i]>=q)j+=w.blocks[i].w;
 return j;
}
V ranked(const W& a,int k){
 V result(a.size());std::iota(result.begin(),result.end(),0);
 std::sort(result.begin(),result.end(),[&](int x,int y){return a[x]!=a[y]?a[x]>a[y]:x<y;});
 result.resize(k);return result;
}
void controls(){
 std::mt19937 g(88237);
 for(int rep=0;rep<1800;++rep){
   const int n=1+g()%16,m=1+g()%7,q=1+g()%m,ns=1+g()%18,nt=1+g()%17;
   Walk w;w.blocks.resize(n);
   for(auto& b:w.blocks){
     b.w=g()%701;b.mask=int(g()%9==0);
     for(int j=0;j<ns;++j)if(g()%4==0)b.e.push_back({j,int(g()%12)});
   }
   std::vector<std::vector<Sparse>> time(m,std::vector<Sparse>(ns));
   for(auto& s:time)for(auto& a:s){
    a.base=g()%45;
    for(int k=0;k<nt;++k)if(g()%3==0)a.alt.push_back({k,a.base+1+int(g()%25)});
   }
   Rec a(n);
   for(auto& s:time)a.add(w,s,0,22);
   auto [B,G]=a.output(w,q,nt);
   for(int f=-1;f<nt;++f){
     long long total=0;
     for(auto& b:w.blocks){
      int good=0;
      for(auto& s:time){
        bool ok=b.mask;
        for(auto [j,c]:b.e)ok|=s[j].get(f)+c<=22;
        good+=ok;
      }
      if(good>=q) total+=b.w;
     }
     assert(total==(f<0?B:B-G[f]));
   }
 }
 std::cout<<"1800 randomized job/egress/departure panels passed\n";
}
int main(int argc,char** argv){
 omp_set_dynamic(0);omp_set_num_threads(1);
 if(argc==2 && std::string(argv[1])=="test"){controls();return 0;}
 if(argc<3)return 2;
 Problem p=load(argv[1]);Walk w=parse(argv[2]);const int q=(w.times.size()+1)/2;
 assert(w.ingress.size()==4);
 double total[2]={0,0};
 for(int o=0;o<4;++o){
  std::vector<double> t[2];
  Check got[2];
  for(int k=0;k<5;++k)for(int j=0;j<2;++j){
    const int mode=(k+j)%2;
    auto start=std::chrono::steady_clock::now();
    got[mode]=result(p,w,o,q,mode);
    auto stop=std::chrono::steady_clock::now();
    t[mode].push_back(std::chrono::duration<double,std::milli>(stop-start).count());
  }
  assert(got[0].answer==got[1].answer);
  auto [nom,loss]=got[0].answer;
  assert(nom==brutewalk(p,w,o,q,-1));
  auto stop=result(p,w,o,q,0,true).stop;
  V top=ranked(loss,10),by_stop=ranked(stop.second,10);
  V checks=top;checks.insert(checks.end(),by_stop.begin(),by_stop.end());
  std::mt19937 rng(7161+o);
  for(int j=0;j<12;++j)checks.push_back(rng()%p.nt);
  std::sort(checks.begin(),checks.end());
  checks.erase(std::unique(checks.begin(),checks.end()),checks.end());
  for(int k:checks)assert(nom-brutewalk(p,w,o,q,k)==loss[k]);
  int shared=0; long long best_on_stop_tie=0;
  for(int k=0;k<p.nt;++k)if(stop.second[k]==stop.second[by_stop[0]])best_on_stop_tie=std::max(best_on_stop_tie,loss[k]);
  for(int k:top)shared+=std::find(by_stop.begin(),by_stop.end(),k)!=by_stop.end();
  std::cout<<"origin="<<o<<" jobs="<<nom<<" max_lost="<<loss[top[0]]<<" lost_for_stop_top="<<loss[by_stop[0]]
           <<" best_jobs_among_stop_ties="<<best_on_stop_tie<<" common_top10="<<shared<<" direct_reruns="<<checks.size()<<" timings (sparse/compact native batch)";
  for(int j=0;j<2;++j){
    std::sort(t[j].begin(),t[j].end());total[j]+=t[j][2];std::cout<<" "<<std::setprecision(8)<<t[j][2];
  }
  std::cout<<"\n"<<std::flush;
 }
 std::cout<<"overall "<<total[0]<<" "<<total[1]<<" blocks "<<w.blocks.size()<<" departures "<<w.times.size()<<" k="<<q<<" trips="<<p.nt<<"\n";
 return 0;
}
