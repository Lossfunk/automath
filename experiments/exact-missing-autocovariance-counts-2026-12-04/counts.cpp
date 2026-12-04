#include <algorithm>
#include <cstdint>
#include <utility>
#include <vector>
#include <cstring>

// Maximal one-runs of a 0/1 mask; count exact valid pairs for all requested lags.
extern "C" uint64_t limited_run_counts(const uint8_t* v,int n,int L,int64_t* out,uint64_t cap) {
    memset(out,0,sizeof(int64_t)*(L+1));
    std::vector<std::pair<int,int>> runs;
    int64_t observed=0;
    for (int i=0;i<n;) {
        if (!v[i]) { ++i; continue; }
        const int a=i;
        while (++i<n && v[i]) {}
        observed += i-a; runs.emplace_back(a,i);
    }
    if (cap != UINT64_MAX) {
        uint64_t count=0;
        size_t j=0;
        for (size_t i=0;i<runs.size();++i) {
            j=std::max(j,i+1);
            while(j<runs.size() && runs[j].first-runs[i].second<L) ++j;
            count += j-i-1;
            if (count>cap) return UINT64_MAX;
        }
    }
    uint64_t pairs=0;
    auto pulse=[&](int k,int v) { if (k<=L) out[k]+=v; };
    for (size_t i=0;i<runs.size();++i) {
        const auto [a,b]=runs[i];
        pulse(b-a,1);
        for (size_t j=i+1;j<runs.size();++j) {
            const auto [c,d]=runs[j];
            if (c-b>=L) break;
            ++pairs;
            pulse(c-b,1); pulse(c-a,-1); pulse(d-b,-1); pulse(d-a,1);
        }
    }
    int64_t value=observed,slope=-static_cast<int64_t>(runs.size());
    for (int k=0;k<=L;++k) {
        slope+=out[k]; out[k]=value; value+=slope;
    }
    return pairs;
}

extern "C" uint64_t run_counts(const uint8_t* v,int n,int L,int64_t* out) {
    return limited_run_counts(v,n,L,out,UINT64_MAX);
}

// Strong exact baseline: count the AND of the mask and a full bit-shift.
extern "C" void packed_counts(const uint8_t* v,int n,int L,int64_t* out) {
    const int B=(n+63)/64;
    std::vector<uint64_t> w(B+1);
    for (int i=0;i<n;++i) if (v[i]) w[i/64]|=uint64_t{1}<<(i%64);
    for (int k=0;k<=L;++k) {
        const int q=k/64,s=k%64,m=(n-k+63)/64;
        int64_t count=0;
        if (!s) {
            for (int j=0;j<m;++j) count+=__builtin_popcountll(w[j]&w[j+q]);
        } else {
            for (int j=0;j<m;++j) {
                uint64_t shifted=(w[j+q]>>s)|(w[j+q+1]<<(64-s));
                count+=__builtin_popcountll(w[j]&shifted);
            }
        }
        out[k]=count;
    }
}
