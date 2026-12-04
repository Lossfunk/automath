/* Independent dense Streitberg–Röhmel baseline, one pass for both tails.
   Inputs: n nonnegative sorted integer scores; fixed k; observed rank sum. */
#include <stdlib.h>
#include <stdint.h>
#include <stddef.h>
int shift(const int *a,int n,int k,int obs,double *out) {
    size_t width=1;
    for(int i=n-k;i<n;++i) width+=a[i];
    if(width*((size_t)k+1)> (1ul<<26)) return -1;
    double *dp=calloc(width*((size_t)k+1),sizeof(double));
    int *lo=calloc(k+1,sizeof(int)), *hi=calloc(k+1,sizeof(int));
    if (!dp || !lo || !hi) {free(dp);free(lo);free(hi);return -1;}
    for(int i=1;i<=k;++i) lo[i]=lo[i-1]+a[i-1];
    dp[0]=1;
    for(int i=0;i<n;++i) {
        int cap=k<i+1?k:i+1;
        int floor=k-(n-i-1); if(floor<1) floor=1;
        for(int j=cap;j>=floor;--j) {
            const double *from=dp+(size_t)(j-1)*width;
            double *to=dp+(size_t)j*width+a[i];
            for(int v=lo[j-1];v<=hi[j-1];++v) to[v]+=from[v];
            hi[j]=hi[j-1]+a[i];
        }
    }
    const double *row=dp+(size_t)k*width;
    long double lower=0, upper=0, den=0;
    for(size_t s=0;s<width;++s) {
        if((int)s<=obs)lower+=row[s];
        if((int)s>=obs)upper+=row[s];
        den+=row[s];
    }
    out[0]=(double)(lower/den);out[1]=(double)(upper/den);out[2]=(double)(width*(k+1)*sizeof(double));
    free(dp);free(lo);free(hi);
    return 0;
}
