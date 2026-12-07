#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
const double inf=numeric_limits<double>::infinity();
using Path=vector<pair<int,int>>;
struct Trace {
  vector<double> x,y;
  bool reset=false;
  int dims=1;
  int nx() const {return x.size()/dims;}
  int ny() const {return y.size()/dims;}
  uint64_t cells=0;
  unsigned choose(double d,double u,double l) { unsigned p=0;double best=d;if(u<best) {p=1;best=u;}if(l<best)p=2;return p; }
  double cost(int i,int j) { if(dims==1){double a=x[i]-y[j];return a*a;} double q=0;for(int k=0;k<dims;k++){double d=x[size_t(i)*dims+k]-y[size_t(j)*dims+k];q+=d*d;}return q; }
  double packed(Path &out) {
    int n=nx(),m=ny();vector<uint8_t> p((uint64_t(n)*m+3)/4);
    vector<double>a(m+1,inf),b(m+1,inf); a[0]=0;
    for(int i=0;i<n;i++){
      b[0]=inf;
      for(int j=0;j<m;j++){
        double c=cost(i,j),d=a[j]+c,u=a[j+1]+c,l=b[j]+c;
        unsigned k=choose(d,u,l);b[j+1]=k==0?d:k==1?u:l;
        uint64_t t=uint64_t(i)*m+j;p[t/4]|=k<<(2*(t%4));
      }
      swap(a,b);
    }
    int i=n-1,j=m-1;
    while(true){
      out.emplace_back(i,j);if(i==0&&j==0)break;
      uint64_t t=uint64_t(i)*m+j;unsigned k=(p[t/4]>>(2*(t%4)))&3;
      i-=k!=2;j-=k!=1;
    }
    reverse(out.begin(),out.end());return a[m];
  }
  double checkpoint(Path& out) {
    const int n=nx(),m=ny(),height=max(1,int(sqrt(32.*n)));
    vector<vector<double>> checkpoints;
    vector<double>a(m+1,inf),b(m+1,inf); a[0]=0;
    auto row=[&](int i, int start, vector<uint8_t>* p){
      b[0]=inf;
      for(int j=0;j<m;j++){
        double c=cost(i,j),d=a[j]+c,u=a[j+1]+c,l=b[j]+c;
        unsigned k=choose(d,u,l);b[j+1]=k==0?d:k==1?u:l;
        if(p){uint64_t t=uint64_t(i-start)*m+j;(*p)[t/4]|=k<<(2*(t%4));}
      }
      swap(a,b);
    };
    for(int i=0;i<n;i++){if(i%height==0)checkpoints.push_back(a);row(i,0,nullptr);}
    double end=a[m];
    int i=n-1,j=m-1;
    while(i>=0){
      int start=(i/height)*height;
      a=checkpoints[start/height];
      vector<uint8_t> p((uint64_t(i-start+1)*m+3)/4);
      for(int r=start;r<=i;r++)row(r,start,&p);
      while(i>=start){
        out.emplace_back(i,j);if(i==0&&j==0){i=-1;break;}
        uint64_t t=uint64_t(i-start)*m+j;unsigned k=(p[t/4]>>(2*(t%4)))&3;
        i-=k!=2;j-=k!=1;
      }
    }
    reverse(out.begin(),out.end());return end;
  }
  double recurse(int i0,int j0,int i1,int j1,double seed,Path& out){
    if(i1-i0<=1||j0==j1){
      int w=j1-j0+1,h=i1-i0+1;vector<double> s(size_t(w)*h,inf);vector<uint8_t> p(s.size());
      s[0]=seed;cells+=s.size();
      for(int i=0;i<h;i++)for(int j=0;j<w;j++)if(i||j){
        double c=cost(i0+i,j0+j);
        double d=(i&&j?s[size_t(i-1)*w+j-1]:inf)+c,u=(i?s[size_t(i-1)*w+j]:inf)+c,l=(j?s[size_t(i)*w+j-1]:inf)+c;
        unsigned k=choose(d,u,l);p[size_t(i)*w+j]=k;s[size_t(i)*w+j]=k==0?d:k==1?u:l;
      }
      size_t start=out.size();
      int i=h-1,j=w-1;
      while(i||j){out.emplace_back(i0+i,j0+j);unsigned k=p[size_t(i)*w+j];i-=k!=2;j-=k!=1;}
      reverse(out.begin()+start,out.end());
      return s.back();
    }
    int mid=(i0+i1)/2, at=-1;double anchor=inf,end=inf;
    {
      int w=j1-j0+1;vector<double>a(w+1,inf),b(w+1,inf),prefix(w+1);
      vector<int>aa(w+1,-1),bb(w+1,-1);
      for(int i=i0;i<=i1;i++){
        for(int j=1;j<=w;j++){
          if(i==i0&&j==1){b[j]=seed;continue;}
          double c=cost(i,j0+j-1),d=a[j-1]+c,u=a[j]+c,l=b[j-1]+c;
          unsigned k=choose(d,u,l);b[j]=k==0?d:k==1?u:l;
          if(i==mid){bb[j]=j;prefix[j]=b[j];}
          else if(i>mid)bb[j]=k==0?aa[j-1]:k==1?aa[j]:bb[j-1];
        }
        swap(a,b);swap(aa,bb);
      }
      at=aa[w];anchor=prefix.at(at);end=a[w];cells+=uint64_t(i1-i0+1)*w;
    }
    recurse(i0,j0,mid,j0+at-1,seed,out);
    recurse(mid,j0+at-1,i1,j1,reset?cost(mid,j0+at-1):anchor,out);
    return end;
  }
  double small(Path&out){out.emplace_back(0,0);return recurse(0,0,nx()-1,ny()-1,cost(0,0),out);}
};
int main(int argc,char**argv){
  if(argc<2)return 2;
  string mode=argv[1];
  if(mode=="test"){
    mt19937 gen(77);size_t reset=0;bool witness=false;
    for(int n=1;n<=6;n++)for(int m=1;m<=6;m++)for(int k=0;k<300;k++){
      Trace t; int domain=k%2 ? 3 : 8;
      const double v[]={0,1,2,1e-10,1e9,-1e9,3,5};
      for(int j=0;j<n;j++)t.x.push_back(v[gen()%domain]);
      for(int j=0;j<m;j++)t.y.push_back(v[gen()%domain]);
      Path a,b,c,q;double A=t.packed(a),B=t.small(b),Q=t.checkpoint(q);if(A!=B||a!=b||A!=Q||a!=q)throw runtime_error("mismatch");
      t.reset=true;t.small(c);
      if(c!=a){++reset;if(!witness){witness=true;for(double e:t.x)cout<<e<<",";cout<<" vs ";for(double e:t.y)cout<<e<<",";cout<<"\n";for(auto P:{a,c}){for(auto [i,j]:P)cout<<i<<":"<<j<<" ";cout<<"\n";}}}
    }
    cout<<"10800 matched, reset differs in "<<reset<<"\n";
  } else {
    if(argc!=6)return 2;
    Trace t;int n=stoi(argv[2]),m=stoi(argv[3]);t.dims=stoi(argv[4]);ifstream f(argv[5]);double e;
    if(n<=0||m<=0||t.dims<=0)return 2;
    double safe=sqrt(numeric_limits<double>::max()/16./(double(n)+m)/t.dims);
    for(size_t k=0;k<(size_t(n)+m)*t.dims;k++){
      if(!(f>>e)||!isfinite(e)||abs(e)>safe)return 3;
      (k<size_t(n)*t.dims?t.x:t.y).push_back(e);
    }
    Path p;double d=mode=="packed"?t.packed(p):mode=="check"?t.checkpoint(p):t.small(p);
    cout.precision(17);cout<<d<<" "<<p.size()<<"\n";
    for(auto [i,j]:p)cout<<i<<" "<<j<<"\n";
    string line; ifstream status("/proc/self/status");while(getline(status,line))if(line.rfind("VmHWM:",0)==0)cerr<<line<<"\n";
    if(t.cells)cerr<<"visited "<<t.cells<<"\n";
  }
}
