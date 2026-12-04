#include "stock_core.h"
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using I = int64_t;
using V = std::vector<I>;
using S = std::vector<int>;
struct M { I xx=0,yy=0,xy=0; bool operator==(const M&) const = default; };
struct Axis { S order,g; V a, f, p, q; int levels=0; };
Axis axis(const arma::vec& v) {
  int n=v.n_elem;
  Axis r{S(n),S(n),V(n),V(n),V(n),V(n)};
  std::iota(r.order.begin(),r.order.end(),0);
  std::sort(r.order.begin(),r.order.end(),[&](int i,int j){return v[i]<v[j];});
  for(int l=0,h;l<n;l=h) {
    for(h=l+1;h<n && v[r.order[h]]==v[r.order[l]];++h){}
    for(int k=l;k<h;++k){int j=r.order[k]; r.g[j]=r.levels; r.a[j]=I(l)+h-n; r.f[j]=h-l;}
    ++r.levels;
  }
  return r;
}
void weighted(Axis& t,const V& b){
  const int n=t.a.size();
  I sa=0,sb=0,ta=std::accumulate(t.a.begin(),t.a.end(),I(0)),tb=std::accumulate(b.begin(),b.end(),I(0));
  for(int l=0,h;l<n;l=h){
    h=l+t.f[t.order[l]];
    for(int k=l;k<h;++k){
      int j=t.order[k];ta-=t.a[j];tb-=b[j];
    }
    for(int k=l;k<h;++k){int j=t.order[k];t.p[j]=ta-sa; t.q[j]=tb-sb;}
    for(int k=l;k<h;++k){int j=t.order[k];sa+=t.a[j];sb+=b[j];}
  }
}
struct BIT {
  S b;
  explicit BIT(int n):b(n+1){}
  void add(int i){for(++i;i<int(b.size());i+=i&-i) ++b[i];}
  int lt(int i) const {int z=0;for(;i>0;i-=i&-i)z+=b[i];return z;}
};
std::vector<M> moments(const arma::vec& x,const arma::vec& y,bool fast){
  int n=x.n_elem;
  if(n<2 || n>500000 || y.n_elem!=x.n_elem || !x.is_finite() || !y.is_finite()) throw std::runtime_error("require finite paired sample, n=2..500000");
  Axis a=axis(x), b=axis(y);
  std::vector<M> out(n);
  if(!fast){
    for(int j=0;j<n;++j){
      M m;
      const int ga=a.g[j],gb=b.g[j];
      for(int i=0;i<n;++i){
        const I d=a.a[i]+(ga>a.g[i])-(ga<a.g[i]);
        const I e=b.a[i]+(gb>b.g[i])-(gb<b.g[i]);
        m.xx+=d*d;m.yy+=e*e;m.xy+=d*e;
      }
      m.xx-=a.a[j]*a.a[j];m.yy-=b.a[j]*b.a[j];m.xy-=a.a[j]*b.a[j];
      out[j]=m;
    }
    return out;
  }
  weighted(a,b.a);weighted(b,a.a);
  M full;
  V Q(n);
  for(int i=0;i<n;++i){
    full.xx+=a.a[i]*a.a[i];full.yy+=b.a[i]*b.a[i];full.xy+=a.a[i]*b.a[i];
  }
  BIT tree(b.levels);
  for(int l=0,h;l<n;l=h){
    h=l+a.f[a.order[l]];
    std::sort(a.order.begin()+l,a.order.begin()+h,
              [&](int i,int j){return b.g[i]<b.g[j];});
    for(int k=l,e;k<h;k=e){
      const int g=b.g[a.order[k]];
      for(e=k+1;e<h && b.g[a.order[e]]==g;++e){}
      const I lower=tree.lt(g), upper=l-tree.lt(g+1);
      const I equal_x_y_sign=(h-e)-(k-l);
      for(int r=k;r<e;++r){
        const int i=a.order[r];
        Q[i]=-b.a[i]-equal_x_y_sign-2*(upper-lower);
      }
    }
    for(int k=l;k<h;++k) tree.add(b.g[a.order[k]]);
  }
  for(int j=0;j<n;++j)
    out[j]={full.xx-a.a[j]*a.a[j]-2*a.p[j]+n-a.f[j],
            full.yy-b.a[j]*b.a[j]-2*b.p[j]+n-b.f[j],
            full.xy-a.a[j]*b.a[j]-a.q[j]-b.q[j]+Q[j]};
  return out;
}
double rho(const M& m){
  if(m.xx<=0||m.yy<=0)return arma::datum::nan;
  return clamp_corr_na(double(m.xy)/std::sqrt(double(m.xx)*double(m.yy)));
}
struct Result { bool ok=false; double lower=arma::datum::nan, upper=arma::datum::nan; arma::vec z; };
Result run(const arma::vec& x,const arma::vec& y,int mode){
  Result o;
  double u=spearman_pair_core(x,y);
  if(!mode) {
    o.ok=spearman_jel_ci_core(x,y,u,.95,o.lower,o.upper,&o.z);
    return o;
  }
  int n=x.n_elem;
  if(n<3 || !std::isfinite(u))return o;
  auto m=moments(x,y,mode==2);
  arma::vec z(n,arma::fill::none);
  for(int i=0;i<n;++i){
    double r=rho(m[i]);
    if(!std::isfinite(r))return o;
    z[i]=n*u-(n-1)*r;
  }
  o.ok=interval_from_pseudo(z,u,.95,o.lower,o.upper);
  o.z=std::move(z);return o;
}
void verify(const arma::vec& x,const arma::vec& y,double& dz,double& de) {
  if(moments(x,y,0)!=moments(x,y,1))throw std::runtime_error("integer moment mismatch");
  Result a=run(x,y,0), b=run(x,y,1), c=run(x,y,2);
  if(a.ok!=c.ok || b.ok!=c.ok)throw std::runtime_error("finite status mismatch");
  if(a.ok){
    de=std::max({de,std::abs(a.lower-c.lower),std::abs(a.upper-c.upper)});
    if(de>1e-9)throw std::runtime_error("endpoint mismatch");
  }
  if(a.z.n_elem!=c.z.n_elem || b.z.n_elem!=c.z.n_elem)throw std::runtime_error("pseudo status mismatch");
  if(a.z.n_elem){
    dz=std::max(dz,arma::abs(a.z-c.z).max());
    if(dz>1e-8 || !arma::approx_equal(b.z,c.z,"absdiff",0))throw std::runtime_error("pseudo mismatch");
  }
}
int main(int argc,char** argv){
  if(argc!=2) return 2;
  std::ifstream is(argv[1]);
  std::vector<double> x,y; double p,q;
  while(is>>p>>q){x.push_back(p);y.push_back(q);}
  if(x.size()<512) return 3;
  arma::vec a(x),b(y);
  double dz=0,de=0;
  verify(a,b,dz,de);
  std::cout<<std::setprecision(13)<< "n="<<x.size()<<" rho="<<spearman_pair_core(a,b)<<" CI=["<<run(a,b,2).lower<<","<<run(a,b,2).upper<<"]\n";
  std::mt19937 gen(812837);
  for(int rep=0;rep<2400;++rep){
    int n=2+gen()%81;
    arma::vec u(n),v(n);
    for(int i=0;i<n;++i){u[i]=gen()%(1+rep%13);v[i]=gen()%(1+(rep/13)%19);}
    if(rep%97==0){u.zeros();u[n-1]=1;}
    if(rep%89==0)v=u;
    if(rep%83==0)v=-u;
    verify(u,v,dz,de);
  }
  std::cout<<"checked 2400 synthetic inputs; max pseudo difference="<<dz<<" max endpoint difference="<<de<<"\n";
  volatile double stay=0;
  for(int prefix : {128,512,int(x.size()/2),int(x.size())}){
    arma::vec u=a.head(prefix),v=b.head(prefix);
    std::vector<double> times[3];
    for(int rep=0;rep<9;++rep) for(int k=0;k<3;++k){
      int mode=(k+rep)%3;
      int iters=mode==0?1:mode==1?4:16;
      auto s=std::chrono::steady_clock::now();
      for(int it=0;it<iters;++it){auto r=run(u,v,mode);stay = stay+r.upper;}
      auto e=std::chrono::steady_clock::now();
      times[mode].push_back(1000.0*std::chrono::duration<double>(e-s).count()/iters);
    }
    std::cout<<"n="<<prefix<<" median ms (stock / sort-once quadratic / sweep): ";
    for(auto &v:times){std::sort(v.begin(),v.end());std::cout<<v[4]<<" ";}
    std::cout<<"\n";
  }
  return !std::isfinite(stay);
}
