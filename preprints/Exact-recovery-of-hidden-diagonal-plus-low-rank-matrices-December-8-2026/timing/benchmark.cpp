#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <atomic>
using namespace std;
using W=uint32_t; using U=uint64_t;
using Clock=chrono::steady_clock;
constexpr W P=65537;
using V=vector<W>;
W mod(U x){return x%P;}
W sub(W a,W b){return a>=b?a-b:a+P-b;}
W powmod(W a,W e){W b=1;for(;e;e>>=1,a=mod(U(a)*a))if(e&1)b=mod(U(a)*b);return b;}

class Oracle {
  V d,u,v;
  int us;
  void wait_call() {
    ++calls;
    if(us){
      auto end=Clock::now()+chrono::microseconds(us);
      while(Clock::now()<end) atomic_signal_fence(memory_order_seq_cst);
    }
  }
public:
  size_t n; int calls=0;
  Oracle(size_t n,int us,unsigned seed,int local): d(n),u(n),v(n),us(us),n(n) {
    mt19937 rng(seed); uniform_int_distribution<W> dist(0,P-1);
    for(size_t i=0;i<n;++i){d[i]=dist(rng);u[i]=dist(rng);v[i]=dist(rng);}
    if(local) for(size_t i=0;i<(local==1?n*3/4:n-4);++i) u[i]=v[i]=0;
  }
  void coordinate(size_t j,W *y){
    wait_call();
    for(size_t i=0;i<n;++i)y[i]=sub(mod(U(u[i])*u[j]),mod(U(v[i])*v[j]));
    y[j]=mod(U(y[j])+d[j]);
  }
  V apply(const V&x){
    wait_call();U a=0,b=0;
    for(size_t i=0;i<n;++i){a+=U(u[i])*x[i];b+=U(v[i])*x[i];}
    W ma=mod(a), mb=mod(b); V y(n);
    for(size_t i=0;i<n;++i)y[i]=sub(mod(U(u[i])*ma+U(d[i])*x[i]),mod(U(v[i])*mb));
    return y;
  }
};

V sweep(Oracle&o){
  V m(o.n*o.n);
  for(size_t i=0;i<o.n;++i)o.coordinate(i,m.data()+i*o.n);
  return m;
}
V powers(W t,size_t n){V x(n,1);for(size_t i=1;i<n;++i)x[i]=mod(U(x[i-1])*t);return x;}
bool invert(vector<V> a,vector<V>&out){
  size_t k=a.size(); out.assign(k,V(k));for(size_t h=0;h<k;++h)out[h][h]=1;
  for(size_t h=0;h<k;++h){
    size_t j=h;while(j<k&&!a[j][h])++j;if(j==k)return false;
    swap(a[j],a[h]);swap(out[j],out[h]);W z=powmod(a[h][h],P-2);
    for(size_t i=0;i<k;++i){a[h][i]=mod(U(a[h][i])*z);out[h][i]=mod(U(out[h][i])*z);}
    for(size_t j=0;j<k;++j)if(j!=h){
      z=a[j][h];for(size_t i=0;i<k;++i){
        a[j][i]=sub(a[j][i],mod(U(z)*a[h][i]));out[j][i]=sub(out[j][i],mod(U(z)*out[h][i]));
      }
    }
  }return true;
}
V five(Oracle&o,W t){
  size_t n=o.n;V s=powers(3,n);array<V,5>x,z;
  for(size_t k=0;k<5;++k,t=mod(U(t)*3)){x[k]=powers(t,n);z[k]=o.apply(x[k]);}
  vector<V> y(4,V(n));
  for(size_t k=0;k<4;++k)for(size_t i=0;i<n;++i)y[k][i]=sub(z[k+1][i],mod(U(s[i])*z[k][i]));
  vector<V> c(4,V(4)),in;
  for(size_t i=0;i<4;++i)for(size_t j=0;j<4;++j){U dot=0;for(size_t l=0;l<n;++l)dot+=U(x[i][l])*y[j][l];c[i][j]=mod(dot);}
  if(!invert(c,in))throw runtime_error("singular seeded rank-four sketch");
  vector<array<W,4>> left(n),right(n);
  for(size_t i=0;i<n;++i)for(size_t j=0;j<4;++j){
    U dot=0;for(size_t k=0;k<4;++k)dot+=U(y[k][i])*in[k][j];
    left[i][j]=sub(0,mod(dot));right[i][j]=y[j][i];
  }
  V recip(P);recip[1]=1;
  for(W i=2;i<P;++i)recip[i]=sub(0,mod(U(P/i)*recip[P%i]));
  V m(n*n);
  for(size_t i=0;i<n;++i){
    U tally=0;const auto l=left[i];W si=s[i]; W*row=m.data()+i*n;
    for(size_t j=0;j<n;++j){
      const auto r=right[j];
      W a=mod(U(l[0])*r[0]+U(l[1])*r[1]+U(l[2])*r[2]+U(l[3])*r[3]);
      row[j]=mod(U(a)*recip[sub(s[j],si)]); tally+=U(row[j])*x[0][j];
    }
    row[i]=mod(U(sub(z[0][i],mod(tally)))*recip[x[0][i]]);
  }return m;
}

bool anchors(Oracle&o,V &m,bool adaptive){
  size_t n=o.n;vector<V>b;vector<size_t> picks;
  vector<V> in;
  array<size_t,4> chosen{};
  bool found=false;
  vector<size_t> order(n);for(size_t i=0;i<n;++i)order[i]=i;
  if(adaptive){mt19937 gen(104729);shuffle(order.begin(),order.end(),gen);}
  for(size_t stop=0;stop<(adaptive?32:4)&&!found;++stop){
    picks.push_back(order[stop]);b.emplace_back(n);
    o.coordinate(picks.back(),b.back().data());
    // The latest queried column must belong to any newly possible cross.
    for(size_t i=0;i<stop&&!found;++i)for(size_t j=i+1;j<stop&&!found;++j){
      W x=b[stop][picks[i]],y=b[stop][picks[j]];
      if(!x&&!y) continue;
      for(size_t k=0;k<stop;++k)if(k!=i&&k!=j){
        W a=b[k][picks[i]],d=b[k][picks[j]];
        if(mod(U(a)*y)==mod(U(d)*x))continue;
        found=invert(vector<V>{{a,x},{d,y}},in);
        if(found){chosen={i,j,k,stop};break;}
      }
    }
  }
  if(!found)return false;
  array<int,4> idx{};vector<int> lookup(n,-1);
  for(size_t g=0;g<4;++g){
    idx[g]=picks[chosen[g]];lookup[idx[g]]=chosen[g];
  }
  const auto &b0=b[chosen[0]],&b1=b[chosen[1]],&b2=b[chosen[2]],&b3=b[chosen[3]];
  auto z=o.apply(V(n,1));m.resize(n*n);
  for(size_t i=0;i<n;++i){
    auto row=m.data()+i*n;U tally=0;
    if(lookup[i]>=0){copy(b[lookup[i]].begin(),b[lookup[i]].end(),row);continue;}
    W a=mod(U(b2[i])*in[0][0]+U(b3[i])*in[1][0]);
    W bcoef=mod(U(b2[i])*in[0][1]+U(b3[i])*in[1][1]);
    for(size_t j=0;j<n;++j){
      row[j]=mod(U(a)*b0[j]+U(bcoef)*b1[j]);
    }
    for(int j:idx)row[j]=b[lookup[j]][i];
    for(size_t j=0;j<n;++j)if(i!=j)tally+=row[j];
    row[i]=sub(z[i],mod(tally));
  }
  return true;
}

int main(){
  cout << "oracle_delay_us,fixture,seed,method,calls,elapsed_ms,entries_verified\n";
  for(int us:{0,100}) for(int loc:{0,1,2}) for(unsigned seed:{20261208u,20261209u,20261210u}){
    size_t n=4096;
    Oracle reference(n,0,seed,loc); V expected=sweep(reference);
    for(int k=0;k<4;++k){
      // Discard the first block. Rotate measured method order.
      for(int o2=0;o2<4;++o2){
        int a=(k+o2)%4; Oracle oracle(n,us,seed,loc); V actual;bool ok=true;
        auto begin=Clock::now();
        if(a==0)actual=sweep(oracle);
        else if(a==1)actual=five(oracle,179);
        else {ok=anchors(oracle,actual,a==3); if(!ok && a==3){actual=five(oracle,179);ok=true;}}
        auto end=Clock::now();
        if(ok && actual!=expected)throw runtime_error("matrix mismatch");
        if(!ok&&!loc)throw runtime_error("unexpected dense anchor failure");
        if(k>0)cout<<us<<','<<(loc==0?"dense":loc==1?"localized":"four_active")<<','<<seed<<','<<
          (a==0?"coordinates":a==1?"five_product":a==2?"anchors":"adaptive_anchors_then_five")<<','<<oracle.calls<<','<<
          fixed<<setprecision(3)<<chrono::duration<double,milli>(end-begin).count()<<','<<(ok?n*n:0)<<'\n';
      }
    }
  }
}
