#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <vector>
using V=std::vector<int>;
using D=std::vector<double>;
struct Group {int p=0,n=0,P=0,N=0; double before=0;};
struct Plan {
 int n,M=0;
 const int32_t* y;
 V rank,positive;
 std::vector<Group> g;
 double total=0;
 Plan(int n,const int32_t* y,const double* x):n(n),y(y),rank(n){
  V order(n);
  std::iota(order.begin(),order.end(),0);
  std::sort(order.begin(),order.end(),[&](int i,int j){return x[i]>x[j];});
  for(int l=0,h=0;l<n;l=h){
   for(h=l+1;h<n&&x[order[l]]==x[order[h]];++h){}
   int p=0, block=g.size();for(int k=l;k<h;++k){rank[order[k]]=block;p+=y[order[k]];}
   M+=p;g.push_back({p,h-l,M,h,total});
   if(p){positive.push_back(block);total+=term(p,M,h);}
  }
 }
 static double term(int p,int P,int N){return p&&N?double(p)*P/N:0;}
 double score()const{return M?total/M:0;}
 void jack(double* out,bool linear)const{
  D after[2]={D(g.size()),D(g.size())};
  if(linear) {
   double a=0,b=0;
   for(int j=int(g.size())-1;j>=0;--j){
    after[0][j]=a;after[1][j]=b;
    auto t=g[j];
    if(t.p&&t.N>1){
     double den=double(t.N)*(t.N-1);
     a+=double(t.p)*t.P/den;
     b+=double(t.p)*(t.P-t.N)/den;
    }
   }
  }
  for(int j=0;j<int(g.size());++j){
   const auto t=g[j];
   for(int z=0;z<2;++z){
    if((z==1 && !t.p)||(z==0 && t.n==t.p))continue;
    if(M==z) { after[z][j]=0;continue;}
    double v=term(t.p-z,t.P-z,t.N-1);
    if(linear)v+=total-term(t.p,t.P,t.N)+after[z][j];
    else{
     v+=t.before;
     auto it=std::upper_bound(positive.begin(),positive.end(),j);
     for(;it!=positive.end();++it){
      auto k=g[*it];v+=term(k.p,k.P-z,k.N-1);
     }
    }
    after[z][j]=v/(M-z);
   }
  }
  for(int i=0;i<n;++i)out[i]=after[y[i]][rank[i]];
 }
 void bootstrap(const int64_t* draws,int repeats,double* out)const{
  V p(g.size()),w(g.size());
  for(int j=0;j<repeats;++j){
   std::fill(p.begin(),p.end(),0);
   std::fill(w.begin(),w.end(),0);
   for(int k=0;k<n;++k){
    int i=draws[k],b=rank[i];++w[b];p[b]+=y[i];
   }
   int N=0,P=0;double raw=0;
   for(int b=0;b<int(g.size());++b){
    N+=w[b];P+=p[b];if(p[b])raw+=double(p[b])*P/N;
   }
   out[j]=P?raw/P:0.0;
   draws+=n;
  }
 }
};
extern "C" void* new_plan(int n,const int32_t* y,const double* s) {return new Plan(n,y,s);}
extern "C" void drop_plan(void* h){delete static_cast<Plan*>(h);}
extern "C" double observed(void* h){return static_cast<Plan*>(h)->score();}
extern "C" void jackknife(void* h,double* out,int linear){static_cast<Plan*>(h)->jack(out,linear!=0);}
extern "C" void bootstrap(void* h,const int64_t* draws,int repeats,double* out){static_cast<Plan*>(h)->bootstrap(draws,repeats,out);}
