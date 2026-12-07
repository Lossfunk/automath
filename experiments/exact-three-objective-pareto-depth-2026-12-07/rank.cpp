#include <algorithm>
#include <cmath>
#include <numeric>
#include <vector>
using namespace std;
struct P { double x,y,z; int zi,rank; };
struct BIT {
    vector<int> v,stamp; int epoch=1;
    explicit BIT(int n):v(n+1),stamp(n+1) {}
    void clear(){++epoch;}
    void add(int p,int r){for(int n=(int)v.size(); p<n;p+=p&-p){
        if(stamp[p]!=epoch){stamp[p]=epoch;v[p]=r;}else v[p]=max(v[p],r);
    }}
    int query(int p) const {int m=0;for(;p>0;p-=p&-p) if(stamp[p]==epoch)m=max(m,v[p]);return m;}
};
static void sweep(vector<P>& a,int l,int r,vector<int>& order,BIT& bit) {
    // Incoming rank updates summarize all predecessor blocks outside [l,r).
    if(r-l<=32){
        for(int i=l;i<r;i++)
            for(int j=l;j<i;j++)
                if(a[j].y<=a[i].y && a[j].zi<=a[i].zi)
                    a[i].rank=max(a[i].rank,a[j].rank+1);
        return;
    }
    int m=l+(r-l)/2;
    sweep(a,l,m,order,bit);
    auto by_y=[&](int i,int j){return a[i].y<a[j].y;};
    for(int i=l;i<r;i++)order[i]=i;
    sort(order.begin()+l,order.begin()+m,by_y);
    sort(order.begin()+m,order.begin()+r,by_y);
    bit.clear();
    int j=l;
    for(int i=m;i<r;i++){
        int u=order[i];
        while(j<m && a[order[j]].y<=a[u].y){
            int v=order[j++];bit.add(a[v].zi,a[v].rank);
        }
        a[u].rank=max(a[u].rank,bit.query(a[u].zi)+1);
    }
    sweep(a,m,r,order,bit);
}
extern "C" int rank_points(const double* q,int n,int d,int *out,int mode) {
    if(n<0 || n>10000000 || (d!=2 && d!=3) || (mode!=0 && mode!=1))return -1;
    if(n==0)return 0;
    for(int i=0;i<n*d;i++)if(!isfinite(q[i]))return -2;
    vector<int> ix(n);iota(ix.begin(),ix.end(),0);
    sort(ix.begin(),ix.end(),[&](int i,int j){
        for(int t=0;t<d;t++){
            double x=q[d*i+t],y=q[d*j+t];
            if(x<y)return true;
            if(x>y)return false;
        }
        return i<j;
    });
    vector<P>a;a.reserve(n);
    vector<int> group(n);
    for(int i:ix){
        const double *p=q+i*d; double z=(d==3?p[2]:0);
        if(a.empty()||a.back().x!=p[0]||a.back().y!=p[1]||a.back().z!=z)
            a.push_back(P{p[0],p[1],z,0,1});
        group[i]=(int)a.size()-1;
    }
    int sz=(int)a.size();
    if(mode==1){
        for(int i=0;i<sz;i++)
            for(int j=0;j<i;j++)
                if(a[j].y<=a[i].y && a[j].z<=a[i].z)a[i].rank=max(a[i].rank,a[j].rank+1);
    }else{
        vector<double> zs;zs.reserve(sz);
        for(const auto&p:a)zs.push_back(d==3?p.z:p.y);
        sort(zs.begin(),zs.end());
        zs.erase(unique(zs.begin(),zs.end()),zs.end());
        for(auto&p:a)p.zi=(int)(lower_bound(zs.begin(),zs.end(),d==3?p.z:p.y)-zs.begin())+1;
        BIT bit((int)zs.size());
        if(d==3){
            vector<int> order(sz);
            sweep(a,0,sz,order,bit);
        }else{
            for(auto&p:a){p.rank=bit.query(p.zi)+1;bit.add(p.zi,p.rank);}
        }
    }
    for(int i=0;i<n;i++)out[i]=a[group[i]].rank;
    return sz;
}
