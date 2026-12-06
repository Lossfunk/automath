#include <algorithm>
#include <vector>
#include <cstdint>
static constexpr int K=266*266;
// Baseline: standard two-pointer exact kernel. Input sorted by timestamp.
extern "C" void roll(const int* t,const int* r,int n,int s,int w,int maxk,int* o){
    std::vector<int> cnt(K);
    int l=0,j=0,card=0;
    for (int k=0;k<=maxk;k++){
        const int end=k*s;
        while(j<n && t[j]<=end) {card+=cnt[r[j]]++==0;++j;}
        while(l<j && t[l]<=end-s*w){card-=--cnt[r[l]]==0;++l;}
        o[k]=card;
    }
}
// Sorting by route first enables independent intervals and linear accumulation.
extern "C" void delta_cpp(const int* b,const int* r,int n,int,int w,int maxk,int* o){
    for(int i=0;i<n;i++){
        int end=b[i]+w;
        if(i+1<n&&r[i+1]==r[i])end=std::min(end,b[i+1]);
        ++o[b[i]];if(end<=maxk)--o[end];
    }
    for(int k=1;k<=maxk;k++)o[k]+=o[k-1];
}
// With new buckets ordered globally, keep one expiration per route. Cancel its
// prior expiration if still active. Accept duplicates; no route sort needed.
extern "C" void dense(const int* b,const int* r,int n,int,int w,int maxk,int* o){
    std::vector<int> expires(K,-1);
    for(int i=0;i<n;i++){
        int old=expires[r[i]], j=b[i], end=j+w;
        if(old>=j){if(old<=maxk)++o[old];}
        else ++o[j];
        if(end<=maxk)--o[end];
        expires[r[i]]=end;
    }
    for(int k=1;k<=maxk;k++)o[k]+=o[k-1];
}
