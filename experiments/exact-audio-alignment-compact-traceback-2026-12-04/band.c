#include <stdint.h>
#include <stdlib.h>

static const int64_t INF=INT64_C(1)<<59;
static inline int minint(int a,int b){return a<b?a:b;}
static inline int maxint(int a,int b){return a>b?a:b;}
static inline int64_t mini(int64_t a,int64_t b){return a<b?a:b;}
static inline int in(int n,int m,const int *lo,const int *hi,int i,int j){
    return i>=0 && i<n && j>=0 && j<m && lo[i]<=j && j<=hi[i];
}
static inline int64_t get(const int64_t *a,int n,int m,const int *lo,const int *hi,
                          int stride,int i,int j){
    return in(n,m,lo,hi,i,j)?a[(size_t)i*stride+(j-lo[i])]:INF;
}
static inline uint32_t d(const uint8_t *a,const uint8_t *b) {
    uint32_t s=0;
    for(int k=0;k<12;k++){int t=(int)a[k]-(int)b[k]; s+=(uint32_t)(t*t);}
    return s;
}
static int portal(int n,int m,const int *lo,const int *hi,int i,int j,int dir){
    int x=i+dir,y=j+dir;
    if(y>=0 && y<m && !in(n,m,lo,hi,i,y))return 1;
    return x>=0 && x<n && (!in(n,m,lo,hi,x,j) ||
                                 (y>=0 && y<m && !in(n,m,lo,hi,x,y)));
}
static inline void update(int64_t *tree,int m,int j,int64_t a){
    for(j++;j<=m;j+=j&-j) if(a<tree[j])tree[j]=a;
}
static inline int64_t query(const int64_t *tree,int j){
    int64_t a=INF;
    for(j++;j>0;j-=j&-j)a=mini(a,tree[j]);
    return a;
}

// out: cost, unweighted escape LB times 2, row/col escape LB times 2,
//      evaluated cell costs, path length, band storage bytes
int solve(const uint8_t *a,const uint8_t *b,int n,int m,int w,
          const int64_t *r,const int64_t *c,int certify,int64_t *out,
          int32_t *pi,int32_t *pj){
    int *lo=malloc((size_t)n*sizeof *lo),*hi=malloc((size_t)n*sizeof *hi);
    if(!lo||!hi) { free(lo);free(hi);return -1;}
    int stride=minint(2*w+1,m);
    for(int i=0;i<n;i++){
        int center=n<=1?0:(int)(((int64_t)i*(m-1)+(n-1)/2)/(n-1));
        lo[i]=maxint(0,center-w); hi[i]=minint(m-1,center+w);
    }
    size_t len=(size_t)n*stride;
    int64_t *F=malloc(len*sizeof *F), *B=NULL, *T=NULL,*U=NULL;
    uint32_t *C=NULL;
    if(certify){
        B=malloc(len*sizeof *B); C=malloc(len*sizeof *C);
        T=malloc((size_t)(m+1)*sizeof *T); U=malloc((size_t)(m+1)*sizeof *U);
    }
    if(!F||(certify&&(!B||!C||!T||!U))){
        free(lo);free(hi);free(F);free(B);free(C);free(T);free(U);return -1;
    }
    out[3]=0;
    for(int i=0;i<n;i++)for(int j=lo[i];j<=hi[i];j++){
        size_t t=(size_t)i*stride+j-lo[i];
        uint32_t s=d(a+(size_t)i*12,b+(size_t)j*12);
        if(certify)C[t]=s;
        int64_t best=i==0&&j==0?0:mini(
            get(F,n,m,lo,hi,stride,i-1,j-1),
            mini(get(F,n,m,lo,hi,stride,i-1,j),get(F,n,m,lo,hi,stride,i,j-1)));
        F[t]=best>=INF?INF:best+s;
        out[3]++;
    }
    out[0]=get(F,n,m,lo,hi,stride,n-1,m-1);
    out[1]=out[2]=INF;out[4]=0;
    out[5]=(int64_t)(len*(certify?(sizeof *F+sizeof *B+sizeof *C):sizeof *F)+
                     n*2*sizeof(int)+(certify?2*(m+1)*sizeof(int64_t):0));
    if(certify&&out[0]<INF) {
        for(int i=n-1;i>=0;i--)for(int j=hi[i];j>=lo[i];j--){
            size_t t=(size_t)i*stride+j-lo[i];
            int64_t best=i==n-1&&j==m-1?0:mini(
                get(B,n,m,lo,hi,stride,i+1,j+1),
                mini(get(B,n,m,lo,hi,stride,i+1,j),get(B,n,m,lo,hi,stride,i,j+1)));
            B[t]=best>=INF?INF:best+C[t];
        }
        for(int j=0;j<=m;j++)T[j]=U[j]=INF;
        for(int i=0;i<n;i++){
            for(int j=lo[i];j<=hi[i];j++){
                size_t t=(size_t)i*stride+j-lo[i];
                if(F[t]<INF&&portal(n,m,lo,hi,i,j,1)){
                    update(T,m,j,2*F[t]); update(U,m,j,2*F[t]-r[i+1]-c[j+1]);
                }
            }
            for(int j=lo[i];j<=hi[i];j++){
                size_t t=(size_t)i*stride+j-lo[i];
                if(B[t]<INF&&portal(n,m,lo,hi,i,j,-1)){
                    int64_t z=query(T,j),q=query(U,j);
                    if(z<INF)out[1]=mini(out[1],z+2*B[t]);
                    if(q<INF)out[2]=mini(out[2],q+2*B[t]+r[i]+c[j]);
                }
            }
        }
    }
    if(out[0]<INF){
        for(int i=n-1,j=m-1;;){
            size_t k=(size_t)out[4]++;
            pi[k]=i;pj[k]=j;
            if(!i&&!j)break;
            int64_t diag=get(F,n,m,lo,hi,stride,i-1,j-1);
            int64_t up=get(F,n,m,lo,hi,stride,i-1,j);
            int64_t left=get(F,n,m,lo,hi,stride,i,j-1);
            if(diag<=up&&diag<=left){--i;--j;}
            else if(up<=left){--i;}
            else{--j;}
        }
    }
    free(lo);free(hi);free(F);free(C);free(B);free(T);free(U);
    return 0;
}

#include <string.h>
// out: cost, evaluated cell costs, trace bytes used, path length, trace capacity.
int prune(const uint8_t *a,const uint8_t *b,int n,int m,int64_t maxcost,
          const int64_t *r,const int64_t *c,int64_t *out,int32_t *pi,int32_t *pj,int packed) {
    int64_t *A=malloc((size_t)m*sizeof *A), *D=malloc((size_t)m*sizeof *D);
    size_t *offset=malloc((size_t)n*sizeof *offset);
    int *lo=malloc((size_t)n*sizeof *lo);
    size_t cap=(size_t)n*8, cnt=0;
    uint8_t *dec=malloc(packed?(cap+3)/4:cap);
    int prevlo=0,prevhi=-1;
    if(!A||!D||!offset||!lo||!dec){free(A);free(D);free(offset);free(lo);free(dec);return -1;}
    out[1]=0;
    for(int i=0;i<n;i++){
        int first=m,last=-1;
        int j=i?prevlo:0;
        int64_t left=INF;
        int64_t after_r=r[n]-r[i+1];
        offset[i]=cnt;
        lo[i]=j;
        for(;j<m && (j<=prevhi+1 || left<INF);j++){
            int64_t diag=(j-1>=prevlo&&j-1<=prevhi)?A[j-1]:INF;
            int64_t up=(j>=prevlo&&j<=prevhi)?A[j]:INF;
            int64_t best=mini(diag,mini(up,left));
            uint8_t dir=best==diag?0:best==up?1:2;
            int64_t after_c=c[m]-c[j+1];
            int64_t h=after_c>after_r?after_c:after_r;
            if(i==0&&j==0)best=0;
            if(best<=maxcost-h){
                best+=d(a+(size_t)i*12,b+(size_t)j*12);
                out[1]++;
                if(best>maxcost-h)best=INF;
            }else best=INF;
            D[j]=left=best;
            if(best<INF){if(j<first)first=j;last=j;}
            if(cnt==cap){
                size_t next=cap*2;
                uint8_t *buf=realloc(dec,packed?(next+3)/4:next);
                if(!buf){free(A);free(D);free(offset);free(lo);free(dec);return -1;}
                dec=buf;cap=next;
            }
            if(packed) {
                unsigned shift=(unsigned)(cnt&3)*2;
                if(!shift) dec[cnt>>2]=0;
                dec[cnt>>2]|=(uint8_t)(dir<<shift);
            } else dec[cnt]=dir;
            cnt++;
        }
        if(last<0){out[0]=INF;free(A);free(D);free(offset);free(lo);free(dec);return 0;}
        prevlo=first;prevhi=last;
        int64_t *tmp=A;A=D;D=tmp;
    }
    out[0]=prevhi==m-1?A[m-1]:INF;
    out[2]=packed?(cnt+3)/4:cnt;out[3]=0;out[4]=packed?(cap+3)/4:cap;
    if(out[0]<INF){
        for(int i=n-1,j=m-1;;){
            size_t k=(size_t)out[3]++;
            pi[k]=i;pj[k]=j;
            if(!i&&!j)break;
            size_t pos=offset[i]+(size_t)(j-lo[i]);
            uint8_t d0=packed?(dec[pos>>2]>>((pos&3)*2))&3:dec[pos];
            if(d0==0){--i;--j;}
            else if(d0==1){--i;}
            else{--j;}
        }
    }
    free(A);free(D);free(offset);free(lo);free(dec);
    return 0;
}

// Rolling-row constrained cost only. A finite score is a feasible upper bound.
int64_t seed(const uint8_t *a,const uint8_t *b,int n,int m,int w) {
    int64_t *A=malloc((size_t)m*sizeof *A),*B=malloc((size_t)m*sizeof *B);
    int plo=0,phi=-1;
    if(!A||!B){free(A);free(B);return INF;}
    for(int i=0;i<n;i++){
        int center=n<=1?0:(int)(((int64_t)i*(m-1)+(n-1)/2)/(n-1));
        int lo=maxint(0,center-w),hi=minint(m-1,center+w);
        int64_t left=INF;
        for(int j=lo;j<=hi;j++){
            int64_t diag=(j-1>=plo&&j-1<=phi)?A[j-1]:INF;
            int64_t up=(j>=plo&&j<=phi)?A[j]:INF;
            int64_t best=(i==0&&j==0)?0:mini(diag,mini(up,left));
            B[j]=left=best>=INF?INF:best+d(a+(size_t)i*12,b+(size_t)j*12);
        }
        int64_t *tmp=B;B=A;A=tmp;
        plo=lo;phi=hi;
    }
    int64_t v=phi==m-1?A[m-1]:INF;
    free(A);free(B);
    return v;
}
