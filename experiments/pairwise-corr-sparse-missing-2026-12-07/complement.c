#include <stdint.h>
#include <stddef.h>
// Output rows correspond to the partner column whose omissions are removed.
// Accumulators are initially zero.
void sparse_correction(size_t n, size_t p,
                       const double *restrict z,
                       const uint8_t *restrict good,
                       double *restrict removed1, double *restrict removed2,
                       uint32_t *restrict removed_n) {
    for (size_t r=0; r<n; ++r) {
        const double *x=z+r*p;
        const uint8_t *v=good+r*p;
        for (size_t j=0;j<p;++j) {
            if (v[j]) continue;
            double *s=removed1+j*p;
            double *q=removed2+j*p;
            uint32_t *c=removed_n+j*p;
            for (size_t i=0;i<p;++i) {
                const double t=x[i];
                s[i]+=t;
                q[i]+=t*t;
                c[i]+=v[i];
            }
        }
    }
}

#include <string.h>
#include <stdlib.h>
int run_correction(size_t n, size_t p, const double *restrict z,
                   const uint8_t *restrict good, double *restrict removed1,
                   double *restrict removed2, uint32_t *restrict removed_n) {
    double *w=malloc(2*p*sizeof(*w));
    if (!w) return 0;
    for (size_t u=0;u<n;) {
        const uint8_t *v=good+u*p;
        size_t first=u++; 
        if (!memchr(v,0,p)) continue;
        while(u<n && !memcmp(v,good+u*p,p)) ++u;
        size_t len=u-first,m=0;
        for (size_t i=0;i<p;++i) m+=v[i]==0;
        if (m==p) continue;
        if (len<3 || m<2) {
            sparse_correction(len,p,z+first*p,good+first*p,removed1,removed2,removed_n);
            continue;
        }
        memset(w,0,2*p*sizeof(*w));
        for (size_t r=first;r<u;++r) {
            const double *x=z+r*p;
            for(size_t i=0;i<p;++i) {
                w[i]+=x[i];
                w[p+i]+=x[i]*x[i];
            }
        }
        for (size_t j=0;j<p;++j) {
            if (v[j]) continue;
            double *s=removed1+j*p,*q=removed2+j*p;
            uint32_t *c=removed_n+j*p;
            for(size_t i=0;i<p;++i) {
                s[i]+=w[i]; q[i]+=w[p+i]; c[i]+=(uint32_t)len*v[i];
            }
        }
    }
    free(w);
    return 1;
}

#include <math.h>
// For ordinary ranges, fuse input mask/anchor, centered data and marginal
// totals. When bounds fail, the wrapper uses separately scaled NumPy passes.
int prepare_fast(size_t n, size_t p, const double *restrict a,
                 double *restrict z, uint8_t *restrict good,
                 uint32_t *restrict nobs,
                 double *restrict glob1, double *restrict glob2) {
    double *tmp=calloc(3*p,sizeof(*tmp));
    if (!tmp) return 0;
    double *anchor=tmp,*scale=tmp+p,*total=tmp+2*p;
    for (size_t j=0;j<p;++j) nobs[j]=0;
    for (size_t r=0;r<n;++r)
      for (size_t j=0;j<p;++j) {
        size_t k=r*p+j;
        double x=a[k];
        int g=isfinite(x);
        good[k]=g;
        if (g) {
            if (nobs[j]==0) anchor[j]=x;
            ++nobs[j];
            double d=x-anchor[j],ad=fabs(d);
            if (!isfinite(d)||ad>1.e150) {free(tmp);return 0;}
            z[k]=d;
            scale[j]=fmax(scale[j],ad);
            total[j]+=d;
        } else z[k]=0;
      }
    for(size_t j=0;j<p;++j) {
      if (scale[j]<1.e-250 && scale[j]>0) {free(tmp);return 0;}
      if (!scale[j]) scale[j]=1;
      total[j] /= (nobs[j] ? nobs[j] : 1);
      scale[j]=1./scale[j];
    }
    for (size_t r=0;r<n;++r)
      for (size_t j=0;j<p;++j) {
        size_t k=r*p+j;
        double d=good[k]?(z[k]-total[j])*scale[j]:0.;
        z[k]=d;
        glob1[j]+=d;glob2[j]+=d*d;
      }
    free(tmp);
    return 1;
}
