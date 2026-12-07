#include <algorithm>
#include <cstdint>
#include <climits>
#include <functional>
#include <queue>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using ll=long long;
using i128=__int128_t;
struct E {int u,v,w;};
using Graph=vector<vector<pair<int,int>>>;
struct Block {vector<int> es,vs;};
static void distances(const Graph& a,int src,bool unit,vector<ll>& d,vector<int>& q) {
    int n=(int)a.size(); d.assign(n,LLONG_MAX); d[src]=0; q.clear(); q.push_back(src);
    if(unit) {
        for(size_t ii=0;ii<q.size();ii++){
            int u=q[ii];ll t=d[u]+1;
            for(auto [v,w]:a[u])if(d[v]==LLONG_MAX){d[v]=t;q.push_back(v);}
        }
    } else {
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<pair<ll,int>>> pq;
        pq.emplace(0,src);
        while(!pq.empty()){
            auto [du,u]=pq.top();pq.pop();
            if(du!=d[u])continue;
            if(u!=src)q.push_back(u);
            for(auto [v,w]:a[u])if(du+w<d[v]){d[v]=du+w;pq.emplace(du+w,v);}
        }
    }
}
static vector<Block> make_blocks(const vector<E>& es,const Graph& inc){
    vector<Block> bs; int n=(int)inc.size(), tick=0;
    vector<int> disc(n,-1),low(n),parent(n,-1),pedge(n,-1),next(n),stack,dfs,mark(n,-1);
    for(int r=0;r<n;r++)if(disc[r]<0){
        disc[r]=low[r]=tick++;dfs.push_back(r);
        while(!dfs.empty()){
            int v=dfs.back();
            if(next[v]<(int)inc[v].size()){
                auto [u,e]=inc[v][next[v]++];
                if(e==pedge[v])continue;
                if(disc[u]<0){
                    parent[u]=v;pedge[u]=e;disc[u]=low[u]=tick++;
                    dfs.push_back(u);stack.push_back(e);
                }else if(disc[u]<disc[v]){
                    low[v]=min(low[v],disc[u]);stack.push_back(e);
                }
            }else{
                dfs.pop_back();
                int p=parent[v];if(p<0)continue;
                low[p]=min(low[p],low[v]);
                if(low[v]>=disc[p]){
                    int b=(int)bs.size();bs.emplace_back();auto& z=bs.back();
                    for(;;){
                        int e=stack.back();stack.pop_back();z.es.push_back(e);
                        for(int u:{es[e].u,es[e].v})if(mark[u]!=b){mark[u]=b;z.vs.push_back(u);}
                        if(e==pedge[v])break;
                    }
                }
            }
        }
    }
    return bs;
}
static void cycle_scores(const Graph&a,const vector<ll>& mass,vector<ll>& out){
    int k=(int)a.size(), prev=-1, v=0;
    vector<int> id(k); vector<ll> P(2*k+1,0);
    for(int j=0;j<k;j++){
        id[j]=v; auto [u,len]=a[v][a[v][0].first==prev?1:0];
        P[j+1]=P[j]+len;prev=v;v=u;
    }
    ll C=P[k];
    for(int j=1;j<=k;j++)P[k+j]=P[j]+C;
    vector<ll> M(2*k+1,0);
    vector<i128> T(2*k+1,0);
    for(int j=0;j<2*k;j++){
        ll w=mass[id[j%k]];
        M[j+1]=M[j]+w;T[j+1]=T[j]+(i128)w*P[j];
    }
    int mid=0;
    for(int i=0;i<k;i++){
        mid=max(mid,i);int end=i+k;
        while(mid+1<end && (i128)2*(P[mid+1]-P[i])<=C)mid++;
        ll wa=M[mid+1]-M[i+1],wb=M[end]-M[mid+1];
        out[id[i]]=(ll)(T[mid+1]-T[i+1]-(i128)P[i]*wa+(i128)(C+P[i])*wb-(T[end]-T[mid+1]));
    }
}
extern "C" int compute(int mode,int n,int m,const int* ed,ll* result,int* reach,ll* stat){
    // Caller supplies a simple undirected graph with positive int32 costs.
    // Components have their own reachability counts. result excludes unreachable nodes.
    if(n<0||m<0||n>30000000||mode<0||mode>2)return -1;
    vector<E>es(m); int maxw=1;
    Graph g(n);
    for(int i=0;i<m;i++){
        auto& e=es[i];e={ed[3*i],ed[3*i+1],ed[3*i+2]};
        if(e.u<0||e.v<0||e.u>=n||e.v>=n||e.u==e.v||e.w<1)return -2;
        maxw=max(maxw,e.w);
        g[e.u].emplace_back(e.v,mode?i:e.w);
        g[e.v].emplace_back(e.u,mode?i:e.w);
    }
    if((i128)n*n*maxw>LLONG_MAX/8)return -3;
    for(int i=0;i<6;i++)stat[i]=0;
    vector<ll>d;vector<int>q;
    if(!mode){
        for(int v=0;v<n;v++){
            distances(g,v,maxw==1,d,q);ll s=0;
            for(int u:q)s+=d[u];
            result[v]=s;reach[v]=(int)q.size();
        }
        return 0;
    }
    auto bs=make_blocks(es,g); int B=(int)bs.size();
    vector<vector<int>>inc(n);
    for(int b=0;b<B;b++){
        const auto& z=bs[b];int k=(int)z.vs.size();
        stat[0]++;stat[1]=max(stat[1],(ll)k);
        stat[2]+=(ll)k*z.es.size();
        for(int v:z.vs)inc[v].push_back(n+b);
    }
    vector<int>parent(n+B,-1),vloc(n,-1),order;
    vector<ll>sub(n+B),delta(n+B);
    for(int root=0;root<n;root++)if(parent[root]<0){
        order.clear();order.push_back(root);parent[root]=root;
        for(size_t ii=0;ii<order.size();ii++){
            int v=order[ii];const auto& ns=(v<n?inc[v]:bs[v-n].vs);
            sub[v]=(v<n);
            for(int u:ns)if(parent[u]<0){parent[u]=v;order.push_back(u);}
        }
        for(size_t ii=order.size();ii>1;ii--){int v=order[ii-1];sub[parent[v]]+=sub[v];}
        ll count=sub[root], total=0;
        for(int b:order)if(b>=n){
            const auto& z=bs[b-n];int k=(int)z.vs.size();int pivot=parent[b];
            vector<ll>mass(k), score(k);
            for(int j=0;j<k;j++){
                int v=z.vs[j];vloc[v]=j;
                mass[j]=v==pivot ? count-sub[b] : sub[v];
            }
            if(k==2 && mode==2){
                int w=es[z.es[0]].w;
                score[0]=mass[1]*w;score[1]=mass[0]*w;stat[3]++;
            }else{
                Graph a(k);bool unit=true;
                for(int e:z.es){
                    const auto& edge=es[e];int u=vloc[edge.u],v=vloc[edge.v],w=edge.w;
                    a[u].emplace_back(v,w);a[v].emplace_back(u,w);unit&=w==1;
                }
                bool cycle=k>2 && (int)z.es.size()==k;
                if(cycle && mode==2){
                    cycle_scores(a,mass,score);stat[4]++;
                }else{
                    stat[5]+=(ll)k*z.es.size();
                    for(int j=0;j<k;j++){
                        distances(a,j,unit,d,q);ll s=0;
                        for(int u:q)s+=d[u]*mass[u];
                        score[j]=s;
                    }
                }
            }
            ll pv=score[vloc[pivot]];total+=pv;
            for(int j=0;j<k;j++)if(z.vs[j]!=pivot)delta[z.vs[j]]=score[j]-pv;
        }
        result[root]=total;reach[root]=(int)count;
        for(int v:order)if(v<n && v!=root){
            result[v]=result[parent[parent[v]]]+delta[v];reach[v]=(int)count;
        }
    }
    return 0;
}
