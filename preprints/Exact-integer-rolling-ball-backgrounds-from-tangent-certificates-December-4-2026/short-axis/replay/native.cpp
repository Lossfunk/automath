#include <algorithm>
#include <cmath>
#include <limits>
#include <vector>
#include <omp.h>
template<class F> void implementation(const F* in, F* out,const F* off,int h,int w,int c,int su,int sv,int sw,int workers){
 const int vdim=2*sv+1,cdim=2*sw+1;
 #pragma omp parallel for schedule(static) num_threads(workers)
 for(int u=0;u<h;++u){
   for(int v=0;v<w;++v)for(int z=0;z<c;++z){
     F best=in[(u*w+v)*c+z]; // The center is always feasible.
     int alo=std::max(-su,-u),ahi=std::min(su,h-1-u);
     int blo=std::max(-sv,-v),bhi=std::min(sv,w-1-v);
     int clo=std::max(-sw,-z),chi=std::min(sw,c-1-z);
     for(int p=alo;p<=ahi;++p){
       const F* a=in+((u+p)*w+v)*c+z;
       const F* k=off+((p+su)*vdim+sv)*cdim+sw;
       for(int q=blo;q<=bhi;++q){
         if(std::isinf(k[q*cdim]))continue;
         const F* b=a+q*c;
         const F* l=k+q*cdim;
         for(int j=clo;j<=chi;++j){
           F d=b[j]+l[j];
           if(d<best)best=d;
         }
       }
     }
     out[(u*w+v)*c+z]=best;
   }
 }
}
extern "C" void native64(const double* a,double* out,const double* b,int h,int w,int c,int u,int v,int z,int workers){
 implementation(a,out,b,h,w,c,u,v,z,workers);
}
extern "C" void native32(const float* a,float* out,const float* b,int h,int w,int c,int u,int v,int z,int workers){
 implementation(a,out,b,h,w,c,u,v,z,workers);
}
