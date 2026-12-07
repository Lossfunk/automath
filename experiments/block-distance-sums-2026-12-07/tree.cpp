#include <vector>
#include <utility>
#include <climits>
#include <algorithm>
using namespace std;
using ll=long long;
extern "C" int forest(int n,int m,const int *es,ll *s,int *reach) {
    if(n<0||m<0)return -1;
    int biggest=1;
    vector<vector<pair<int,int>>>a(n);
    for(int i=0;i<m;i++){
        int u=es[3*i],v=es[3*i+1],w=es[3*i+2];
        if(u<0||v<0||u>=n||v>=n||u==v||w<1)return -2;
        biggest=max(biggest,w);
        a[u].emplace_back(v,w);a[v].emplace_back(u,w);
    }
    if((__int128)n*n*biggest>LLONG_MAX/8)return -3;
    vector<int> par(n,-1),edge(n),count(n),q;vector<ll> depth(n);
    for(int root=0;root<n;root++)if(par[root]<0){
        q.clear();q.push_back(root);par[root]=root;ll sum=0;
        for(size_t i=0;i<q.size();i++){
            int u=q[i];sum+=depth[u];count[u]=1;
            for(auto [v,w]:a[u]){
                if(v==par[u])continue;
                if(par[v]>=0)return -4;
                par[v]=u;edge[v]=w;depth[v]=depth[u]+w;q.push_back(v);
            }
        }
        for(size_t i=q.size();i>1;i--){int u=q[i-1];count[par[u]]+=count[u];}
        s[root]=sum;
        for(int u:q){if(u!=root)s[u]=s[par[u]]+(ll)edge[u]*(count[root]-2*count[u]);reach[u]=count[root];}
    }
    return 0;
}
