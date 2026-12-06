#include <cstdint>
#include <cmath>
#include <limits>
using I=std::int64_t;
using U=std::uint16_t;
extern "C" void add(const U* in, I* s, I* q, I len){
    for (I j=0;j<len;++j){
        I x=in[j]; s[j]+=x; q[j]+=x*x;
    }
}
extern "C" void kept(const U* in, const I* s, const I* cut, I n,
                     I* r, I* v, I* m, I len){
    for (I j=0;j<len;++j){
        I x=in[j], difference=n*x-s[j];
        if(difference*difference <= cut[j]){
            r[j]+=x; v[j]+=x*x; ++m[j];
        }
    }
}
extern "C" void emit(const I* s,const I* q,const I* m,I fixed,I len,
                      double* a,double* u, std::uint8_t* mask){
    for(I j=0;j<len;++j){
        I n=fixed?fixed:m[j];
        if(n==0){a[j]=u[j]=std::numeric_limits<double>::quiet_NaN();mask[j]=1;}
        else {
           a[j]=double(s[j])/double(n);
           u[j]=std::sqrt(double(n*q[j]-s[j]*s[j]))/(double(n)*std::sqrt(double(n)));
           mask[j]=0;
        }
    }
}
extern "C" void wupdate(const U* in, double* m, double* d, double inv, I len){
    for (I j=0;j<len;++j) {
        const double dx=double(in[j])-m[j];
        m[j]+=dx*inv;
        d[j]+=dx*(double(in[j])-m[j]);
    }
}
extern "C" void wkept(const U* in, const double* low, const double* high,
                      double* m2,double* d2,I* counts,I len){
    for(I j=0;j<len;++j){
        const double x=double(in[j]);
        if(x>=low[j] && x<=high[j]){
            const I c=++counts[j];
            const double dx=x-m2[j];m2[j]+=dx/double(c);d2[j]+=dx*(x-m2[j]);
        }
    }
}
extern "C" void wemit(const double* s,const double* q,const I* m,I fixed,I len,
                      double* a,double* u, std::uint8_t* mask){
    for(I j=0;j<len;++j){
        I n=fixed?fixed:m[j];
        if(n==0){a[j]=u[j]=std::numeric_limits<double>::quiet_NaN();mask[j]=1;}
        else {
           a[j]=s[j]; u[j]=std::sqrt(q[j])/double(n); mask[j]=0;
        }
    }
}
