#include <cstdint>
#include <vector>
#include <algorithm>
extern "C" void exact(int n,int p,const int32_t* run,const int32_t* ord,
                      const uint8_t* present,const int32_t* pairs,int m,int64_t* out) {
  std::vector<int32_t> tmp(n), inds(n);
  for(int k=0;k<m;k++){
    int a=pairs[2*k],b=pairs[2*k+1];
    auto ma=present+a*n,mb=present+b*n;
    int nn=0;
    for(int i=0;i<n;i++)nn += (ma[i] & mb[i]);
    int64_t c=0,ss=0,tt=0;
    if(nn>=2){
      for(int side=0;side<2;side++){
        int v=side?a:b;
        auto O=ord+v*n; auto G=run+v*n;
        int j=0,L=0;
        while(j<n && G[j]>0) {
          int R=L, end=j+G[j];
          for(int it=j;it<end;it++){
            int i=O[it];
            if(ma[i]&mb[i]) inds[R++]=i;
          }
          int64_t r=L+R-nn;
          if(!side){
            if(R>L){
              tt += (R-L)*r*r;
              for(int z=L;z<R;z++) tmp[inds[z]]=r;
            }
          }else{
            if(R>L){
              ss += (R-L)*r*r;
              int64_t s=0;
              for(int z=L;z<R;z++) s+=tmp[inds[z]];
              c += s*r;
            }
          }
          L=R;j=end;
        }
      }
    }
    out[3*k]=c;out[3*k+1]=ss;out[3*k+2]=tt;
  }
}
