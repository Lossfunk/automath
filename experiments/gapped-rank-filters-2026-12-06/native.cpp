#include <algorithm>
#include <cstdint>
#include <utility>
#include <vector>
#include <ext/pb_ds/assoc_container.hpp>
#include <ext/pb_ds/tree_policy.hpp>
using Pair=std::pair<uint16_t,int>;
using Tree=__gnu_pbds::tree<Pair,__gnu_pbds::null_type,std::less<Pair>,
        __gnu_pbds::rb_tree_tag,__gnu_pbds::tree_order_statistics_node_update>;
extern "C" int tree_rank(const uint16_t *p, uint16_t *out, int n, const int *selected,
             int m, const int *drop,int nd,const int *enter,int ne,int s,int k,int) {
    for(int r=0;r<s && r<n;r++) {
        Tree t;
        for(int j=0;j<m;j++) t.insert({p[r+selected[j]],r+selected[j]});
        out[r]=t.find_by_order(k)->first;
        for(int i=r+s;i<n;i+=s) {
            for(int j=0;j<nd;j++) t.erase({p[i-s+drop[j]], i-s+drop[j]});
            for(int j=0;j<ne;j++) t.insert({p[i+enter[j]],i+enter[j]});
            out[i]=t.find_by_order(k)->first;
        }
    }
    return 0;
}
extern "C" int direct_rank(const uint16_t *p,uint16_t *out, int n,const int *selected,
             int m,const int *,int,const int *,int,int,int k,int) {
    std::vector<uint16_t> a(m);
    for(int i=0;i<n;i++) {
        for(int j=0;j<m;j++) a[j]=p[i+selected[j]];
        std::nth_element(a.begin(),a.begin()+k,a.end());
        out[i]=a[k];
    }
    return 0;
}
