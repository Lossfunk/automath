#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using std::vector;
using Z=mpz_class;
using I=long;
static Z power(unsigned long a,unsigned long b){Z z; mpz_ui_pow_ui(z.get_mpz_t(),a,b); return z;}
struct Group {
 unsigned long n,m; vector<I> v; vector<unsigned long> c{0};
 explicit Group(vector<I> x) {
  n=x.size(); assert(n>0 && n%2==0); m=n/2;
  std::sort(x.begin(),x.end());
  for(size_t i=0,j=0;i<x.size();i=j){
    for(j=i+1;j<x.size()&&x[j]==x[i];++j){}
    v.push_back(x[i]);c.push_back(j);
  }
 }
 std::pair<I,I> proposal(bool enumerate=false) const {
  const long double lk=lgammal(n+1.)-2*lgammal(m+1.), k=expl(lk);
  vector<long double> lf,hf, af;
  for(auto a:c){lf.push_back(powl((long double)a/n,m));hf.push_back(powl((long double)(n-a)/n,m));}
  for(size_t i=0;i<v.size();++i)af.push_back(lf[i+1]-lf[i]);
  std::map<size_t,long double> ts;
  auto approx=[&](I t){
    size_t q=std::upper_bound(v.begin(),v.end(),t>=0?t/2:(t-1)/2)-v.begin(),j=v.size();
    auto [it,fresh]=ts.try_emplace(q);
    if(fresh&&q==v.size())it->second=1;
    if(fresh&&q>0&&q<v.size()){
      long double p=(long double)std::min(c[q],n-c[q])/n, ratio=p/(1-p);
      long double cur=expl(lk+m*(logl(p)+log1pl(-p))), center=cur, s=0;
      for(unsigned long h=m;h<n;++h){
        cur*=ratio*(n-h)/(h+1);
        s+=cur;
        if(cur<1e-23L)break;
      }
      it->second=c[q]>n-c[q]?1-center-s:s;
    }
    long double extra=0;
    for(size_t i=0;i<q;++i){
      while(j>q&&v[i]+v[j-1]>t)--j;
      if(j==q)break;
      extra+=af[i]*(hf[q]-hf[j]);
    }
    return it->second+k*extra;
  };
  vector<I> support;
  if(enumerate){
    support.reserve(v.size()*(v.size()+1)/2);
    for(size_t i=0;i<v.size();++i)for(size_t j=i;j<v.size();++j)support.push_back(v[i]+v[j]);
    std::sort(support.begin(),support.end());
    support.erase(std::unique(support.begin(),support.end()),support.end());
  }
  auto guess=[&](long double p){
    if(enumerate){
      auto it=std::lower_bound(support.begin(),support.end(),p,[&](I t,long double target){return approx(t)<target;});
      return it==support.end()?support.back():*it;
    }
    I l=2*v.front(),h=2*v.back();
    while(l<h){I t=l+(h-l)/2;if(approx(t)>=p)h=t;else l=t+1;}
    return l;
  };
  I a=guess(.025L), b=guess(.975L);
  return {a,b};
 }
};
struct State : Group {
 vector<Z> lo,hi,A,B; std::map<size_t,Z> tails;
 Z N,K; int queries=0; size_t terms=0;
 explicit State(vector<I> x): State(Group(std::move(x))) {}
 explicit State(Group g): Group(std::move(g)) {
  N=power(n,n); mpz_bin_uiui(K.get_mpz_t(),n,m);
  for(auto a:c){lo.push_back(power(a,m));hi.push_back(power(n-a,m));}
  for(size_t i=0;i<v.size();++i){A.emplace_back(lo[i+1]-lo[i]);B.emplace_back(hi[i]-hi[i+1]);}
 }
 const Z& tail(size_t q) {
  auto [it,fresh]=tails.try_emplace(q); auto& r=it->second;
  if(!fresh || q==0) return r;
  if(q==v.size()){r=N;return r;}
  unsigned long a=c[q], b=n-a;
  Z t=K*lo[q]*hi[q];
  if(a>b) {
    // Symmetric upper tail for smaller success probability, then complement.
    std::swap(a,b);
    r=N-t;
    for(unsigned long k=m;k<n;++k){
      t*=((n-k)*a); mpz_divexact_ui(t.get_mpz_t(),t.get_mpz_t(),(k+1)*b); r-=t;
    }
  } else {
    for(unsigned long k=m;k<n;++k){
      t*=((n-k)*a); mpz_divexact_ui(t.get_mpz_t(),t.get_mpz_t(),(k+1)*b); r+=t;
    }
  }
  return r;
 }
 Z cdf(I t) {
  ++queries;
  size_t q=std::upper_bound(v.begin(),v.end(),t>=0?t/2:(t-1)/2)-v.begin(),j=v.size();
  Z extra=0;
  for(size_t i=0;i<q;++i){
    while(j>q && v[i]+v[j-1]>t) --j;
    if(j==q) break;
    Z suffix=hi[q]-hi[j];
    mpz_addmul(extra.get_mpz_t(),A[i].get_mpz_t(),suffix.get_mpz_t());
    ++terms;
  }
  return tail(q)+K*extra;
 }
 Z diag(size_t i) {
  return tail(i+1)-tail(i)-K*lo[i]*B[i];
 }
 std::pair<I,I> direct() {
  auto get=[&](unsigned p){
    I l=2*v.front(),h=2*v.back();
    while(l<h){I t=l+(h-l)/2; if(cdf(t)*40>=p*N)h=t;else l=t+1;}
    return l;
  };
  I a=get(1),b=get(39);return {a,b};
 }
 std::pair<I,I> certified(bool enumerate=false) {
  // A floating proposal NEVER decides the endpoint. Certify both
  // sides of each candidate on the integer grid, otherwise fall back.
  if(n>10000 || v.size()<32)return direct();
  auto [a,b]=proposal(enumerate);
  if(cdf(a-1)*40<N && cdf(a)*40>=N && cdf(b-1)*40<39*N && cdf(b)*40>=39*N)
    return {a,b};
  return direct();
 }
 std::pair<I,I> pairs() {
  // Optimized exact pair-mass scan: compact entries; sum weights only in
  // two 2.5% outer tails; reuse the chosen central-slot count globally.
  struct Pair{I t; uint32_t i,j;};
  vector<Pair> ps;ps.reserve(v.size()*(v.size()+1)/2);
  for(uint32_t i=0;i<v.size();++i)for(uint32_t j=i;j<v.size();++j)ps.push_back({v[i]+v[j],i,j});
  std::sort(ps.begin(),ps.end(),[](auto& a,auto& b){return a.t<b.t;});
  auto scan=[&](bool reverse){
    // Off-diagonal sum is in units of K; turn p cutoff into integer target
    // in those units, recomputed only when a diagonal changes the residual.
    Z diagSum=0,offSum=0,limit,D=40*K;
    auto reset=[&](){Z rem=N-40*diagSum; if(reverse)mpz_fdiv_q(limit.get_mpz_t(),rem.get_mpz_t(),D.get_mpz_t()),++limit;
      else mpz_cdiv_q(limit.get_mpz_t(),rem.get_mpz_t(),D.get_mpz_t());};
    reset();
    for(size_t k=0;k<ps.size();++k){
      auto [t,i,j]=ps[reverse?ps.size()-1-k:k];
      if(i==j){diagSum+=diag(i);reset();}
      else mpz_addmul(offSum.get_mpz_t(),A[i].get_mpz_t(),B[j].get_mpz_t());
      if(offSum>=limit) return t;
    }
    std::abort();
  };
  I a=scan(false),b=scan(true);return {a,b};
 }
};
#include "bounded.hpp"
int main(int argc,char**argv){
 if(argc<3)return 2;
 std::ifstream in(argv[1]);vector<I> x;
 for(I a;in>>a;){
  if(a < -1000000000000000L || a > 1000000000000000L){std::cerr<<"input outside the integer grid limit\n";return 2;}
  x.push_back(a);
 }
 if(!in.eof() || x.empty() || x.size()%2 || x.size()>10000){std::cerr<<"expected a positive even sample of up to 10000 integers\n";return 2;}
 std::string mode=argv[2];int reps=argc>3?std::stoi(argv[3]):1;
 for(int r=0;r<reps;++r){
  auto t=std::chrono::steady_clock::now();
  Bench result = run(x,mode);
  double ms=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count();
  auto [a,b]=result.ends;
  std::cout<<mode<<' '<<x.size()<<' '<<result.levels<<' '<<a<<' '<<b<<' '<<ms<<' '<<result.fallback<<std::endl;
  State s(x);
  require(s.cdf(a-1)*40<s.N && s.cdf(a)*40>=s.N);
  require(s.cdf(b-1)*40<39*s.N && s.cdf(b)*40>=39*s.N);
 }
 return 0;
}
