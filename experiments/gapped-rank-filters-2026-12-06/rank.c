#include <stdint.h>
#include <stdlib.h>
static inline void add(int *bit, int v, int delta, int levels) {
    for (int p=v+1;p<=levels;p+=p&-p) bit[p]+=delta;
}
static inline int select_rank(int *bit, int rank, int levels) {
    int p=0;
    for (int k=levels;k>0;k>>=1) {
        int j=p+k;
        if (j<=levels && bit[j]<=rank) {p=j;rank-=bit[j];}
    }
    return p;
}
int filter_rank(const uint16_t *p, uint16_t *out, int n, const int *selected,
                int m, const int *drop, int nd, const int *enter, int ne,
                int stride, int rank, int levels) {
    int *bit=calloc((size_t)levels+1,sizeof(int));
    if(!bit) return -1;
    for(int r=0;r<stride && r<n;r++) {
        for(int j=0;j<=levels;j++) bit[j]=0;
        for(int j=0;j<m;j++) add(bit,p[r+selected[j]],1,levels);
        out[r]=select_rank(bit,rank,levels);
        for(int i=r+stride;i<n;i+=stride) {
            for(int j=0;j<nd;j++) add(bit,p[i-stride+drop[j]],-1,levels);
            for(int j=0;j<ne;j++) add(bit,p[i+enter[j]],1,levels);
            out[i]=select_rank(bit,rank,levels);
        }
    }
    free(bit);
    return 0;
}
