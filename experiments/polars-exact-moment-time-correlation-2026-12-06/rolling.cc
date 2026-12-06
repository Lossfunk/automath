#include <cmath>
#include <cstdint>
#include <limits>

extern "C" int rolling(const int64_t* t,const int64_t* x,const int64_t* y, int64_t n,int64_t w,double* out) {
    if (w <= 0 || n < 0 || n > 4000000) return 0;
    for(int64_t i=0;i<n;++i)
        if ((i&&t[i]<t[i-1])||x[i]<-1000000||x[i]>1000000||y[i]<-1000000||y[i]>1000000) return 0;
    int64_t l=0,r=0,sx=0,sy=0,sxx=0,syy=0,sxy=0;
    for(int64_t i=0,j; i<n; i=j) {
        for(j=i+1;j<n&&t[j]==t[i];++j){}
        while(r<j) {auto a=x[r],b=y[r]; ++r; sx+=a;sy+=b;sxx+=a*a;syy+=b*b;sxy+=a*b;}
        while(l<r && (__int128)t[l] <= (__int128)t[i]-w) {
           auto a=x[l],b=y[l]; ++l; sx-=a;sy-=b;sxx-=a*a;syy-=b*b;sxy-=a*b;
        }
        __int128 k=r-l;
        auto vx=k*sxx-(__int128)sx*sx, vy=k*syy-(__int128)sy*sy, cv=k*sxy-(__int128)sx*sy;
        double rho = vx>0&&vy>0 ? double(cv)/std::sqrt(double(vx)*double(vy)) : std::numeric_limits<double>::quiet_NaN();
        for(auto z=i;z<j;++z) out[z]=rho;
    }
    return 1;
}
