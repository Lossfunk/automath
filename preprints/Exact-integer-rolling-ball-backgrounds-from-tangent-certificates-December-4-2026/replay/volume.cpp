#define main image_main
#include "ball.cpp"
#undef main

struct Vol {
 std::array<int,3> dim,stride;
 I a;
 int index(const std::array<int,3>& p) const { return p[0]*stride[0]+p[1]*stride[1]+p[2]; }
 std::array<int,3> location(int i) const {return {i/stride[0],(i%stride[0])/stride[1],i%stride[1]};}
};
Vol load_vol(const std::string& fn){
 std::ifstream f(fn,std::ios::binary); Vol v;
 f.read(reinterpret_cast<char*>(v.dim.data()),12);
 for(auto d:v.dim)if(!f||d<1||d>512)throw std::runtime_error("bad dimension");
 v.stride={v.dim[1]*v.dim[2],v.dim[2],1};
 std::vector<uint16_t> b(v.dim[0]*v.stride[0]);
 f.read(reinterpret_cast<char*>(b.data()),2*b.size());if(!f)throw std::runtime_error("bad input");
 v.a.assign(b.begin(),b.end());return v;
}
I volume_scan(const Vol& v,const Ball& b){
 I out(v.a.size());
 #pragma omp parallel for schedule(static)
 for(int j=0;j<int(v.a.size());++j){
  auto p=v.location(j);
  int best=v.a[j];
  for(int z=std::max(0,p[0]-b.r);z<std::min(v.dim[0],p[0]+b.r+1);++z){
   int dz=sq(z-p[0]);
   int rr=int(std::sqrt(b.t-dz));
   for(int y=std::max(0,p[1]-rr);y<std::min(v.dim[1],p[1]+rr+1);++y){
    int ds=dz+sq(y-p[1]),rr2=int(std::sqrt(b.t-ds));
    const int* row=v.a.data()+z*v.stride[0]+y*v.stride[1];
    const int* k=b.k.data()+ds;
    for(int x=std::max(0,p[2]-rr2);x<std::min(v.dim[2],p[2]+rr2+1);++x)
     best=std::min(best,row[x]+k[sq(x-p[2])]);
   }
  }
  out[j]=best;
 }
 return out;
}
struct Box3 {
 std::array<int,3> lo,hi;
 int low=65535;
 std::array<int,2> child{{-1,-1}};
};
struct Tree3 {
 const Vol& v; const Ball& b; std::vector<Box3> box;
 Tree3(const Vol& v,const Ball& b):v(v),b(b){split({0,0,0},{v.dim[0]-1,v.dim[1]-1,v.dim[2]-1});}
 int split(std::array<int,3> lo,std::array<int,3> hi){
  int vtx=box.size(),axis=0,sz=1;box.push_back({lo,hi});
  for(int a=0;a<3;++a){
   sz*=hi[a]-lo[a]+1;
   if(hi[a]-lo[a]>hi[axis]-lo[axis])axis=a;
  }
  if(sz<=24){
   for(int z=lo[0];z<=hi[0];++z)for(int y=lo[1];y<=hi[1];++y)for(int x=lo[2];x<=hi[2];++x)
    box[vtx].low=std::min(box[vtx].low,v.a[v.index({z,y,x})]);
  }else{
   auto h=hi,l=lo;h[axis]=(hi[axis]+lo[axis])/2;l[axis]=h[axis]+1;
   int a=split(lo,h),d=split(l,hi);
   box[vtx].child={a,d};box[vtx].low=std::min(box[a].low,box[d].low);
  }
  return vtx;
 }
 int lower(int i,const std::array<int,3>& p) const{
  const Box3& t=box[i];int d=0;
  for(int a=0;a<3;++a)d+=sq(coordgap(p[a],t.lo[a],t.hi[a]));
  return d>b.t?INF:t.low+b.k[d];
 }
 void search(int i,const std::array<int,3>& p,int l,int& best) const{
  if(l>=best)return;
  const Box3& t=box[i];
  if(t.child[0]<0){
   for(int z=t.lo[0];z<=t.hi[0];++z)for(int y=t.lo[1];y<=t.hi[1];++y){
    int d=sq(z-p[0])+sq(y-p[1]);
    for(int x=t.lo[2];x<=t.hi[2];++x){
     int s=d+sq(x-p[2]);
     if(s<=b.t)best=std::min(best,v.a[v.index({z,y,x})]+b.k[s]);
    }
   }
  }else{
   int a=t.child[0],c=t.child[1],L=lower(a,p),R=lower(c,p);
   if(L>R){std::swap(a,c);std::swap(L,R);}
   search(a,p,L,best);search(c,p,R,best);
  }
 }
};
void cert3(const Vol& v,const Ball& b,int m,I& L,I& U){
 int n=v.a.size(),s=2*m,shift=sq(b.r-m);
 I src(n),dst(n),f(n),g(n);
 #pragma omp parallel for
 for(int j=0;j<n;++j){src[j]=j;f[j]=s*v.a[j];}
 for(int a=2;a>=0;--a){
  int len=v.dim[a],stride=v.stride[a];
  #pragma omp parallel
  {
   Trace t(len);I line(len),w(len),d(len);
   #pragma omp for schedule(static)
   for(int x=0;x<n/len;++x){
    int head=(x/stride)*stride*len+x%stride;
    for(int j=0;j<len;++j)line[j]=f[head+j*stride];
    edt(line.data(),d.data(),w.data(),len,t);
    for(int j=0;j<len;++j){
     int i=head+j*stride;g[i]=d[j];dst[i]=src[head+w[j]*stride];
    }
   }
  }
  g.swap(f);dst.swap(src);
 }
 #pragma omp parallel for
 for(int j=0;j<n;++j){
  if(L[j]==U[j])continue;
  L[j]=std::max(L[j],floordiv(f[j]-shift,s));
  auto a=v.location(j),q=v.location(src[j]);
  int d=sq(a[0]-q[0])+sq(a[1]-q[1])+sq(a[2]-q[2]);
  if(d<=b.t)U[j]=std::min(U[j],v.a[src[j]]+b.k[d]);
  assert(L[j]<=U[j]);
 }
}
Answer solve3(const Vol& v,const Ball& b,int passes){
 I U=v.a,L(v.a.size(),*std::min_element(v.a.begin(),v.a.end())),todo;
 int n=v.a.size();
 for(int m : {b.r,7*b.r/8,3*b.r/4,b.r/2}){
  if(passes--<=0 || m<=0)break;
  cert3(v,b,m,L,U);
  int remain=0;for(int i=0;i<n;++i)remain+=(L[i]!=U[i]);
  todo.push_back(remain);
  if(!remain)return {std::move(U),std::move(todo)};
 }
 Tree3 t(v,b);
 #pragma omp parallel for schedule(static)
 for(int j=0;j<n;++j)if(L[j]!=U[j]){
  auto p=v.location(j);t.search(0,p,t.lower(0,p),U[j]);
 }
 return {std::move(U),std::move(todo)};
}
int main(int argc,char** argv){
 if(argc<3)return 2;
 omp_set_dynamic(0);omp_set_num_threads(std::stoi(argv[1]));
 if(std::string(argv[2])=="test"){
  std::mt19937 g(4912);
  for(int i=0;i<120;++i){
   std::array<int,3> d{1+int(g()%12),1+int(g()%14),1+int(g()%18)};
   Vol v{d,{d[1]*d[2],d[2],1},I(d[0]*d[1]*d[2])};
   for(auto& a:v.a)a=g()%(i%2?5:65536);
   Ball b(1+g()%16);
   auto x=volume_scan(v,b);
   if(x!=solve3(v,b,0).counts||x!=solve3(v,b,4).counts)throw std::runtime_error("3D mismatch");
  }
  std::cout<<"120 exact random volumes passed\n";return 0;
 }
 if(argc!=6)return 2;
 auto v=load_vol(argv[2]);int r=std::stoi(argv[3]),n=std::stoi(argv[4]);
 if(r<1||r>512||n<1||n>15)return 2;
 std::vector<double> time[4];
 I expect,last_todo;
 for(int k=0;k<n;++k)for(int j=0;j<4;++j){
  int m=(k+j)%4;
  auto s=std::chrono::steady_clock::now();
  Answer result=m==0?Answer{volume_scan(v,Ball(r)),{}}:solve3(v,Ball(r),m==1?0:m==2?1:4);
  auto e=std::chrono::steady_clock::now();
  if(expect.empty())expect=result.counts;
  if(expect!=result.counts)throw std::runtime_error("volume error");
  if(m==3)last_todo=result.work;
  time[m].push_back(std::chrono::duration<double,std::milli>(e-s).count());
 }
 std::vector<uint16_t> out(expect.begin(),expect.end());
 std::ofstream f(argv[5],std::ios::binary);
 f.write(reinterpret_cast<const char*>(out.data()),2*out.size());
 std::cout<<"Volume radius "<<r<<" n="<<expect.size()<<" ms (scan, tree, 1 tangent, 4 tangents): ";
 for(auto& t:time){std::sort(t.begin(),t.end());std::cout<<std::setprecision(7)<<t[n/2]<<" ";}
 std::cout<<"unresolved ";for(auto i:last_todo)std::cout<<i<<" ";std::cout<<"\n";
}
