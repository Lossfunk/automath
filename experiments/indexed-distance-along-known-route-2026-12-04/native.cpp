#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <memory>
#include <vector>

struct XY { double x,y; };
struct Segment { double ax,ay,bx,by,x,y,n,len,start; int id; };
struct Box {
  double lx=INFINITY,ly=INFINITY,hx=-INFINITY,hy=-INFINITY;
  void add(const Segment &s) {
    lx=std::min(lx,std::min(s.ax,s.bx)); ly=std::min(ly,std::min(s.ay,s.by));
    hx=std::max(hx,std::max(s.ax,s.bx)); hy=std::max(hy,std::max(s.ay,s.by));
  }
  double min2(const XY &q) const {
    double x=std::max({0.,lx-q.x,q.x-hx}), y=std::max({0.,ly-q.y,q.y-hy});
    return x*x+y*y;
  }
};
struct Node { Box box; int first,last,left,right; };
struct Hit { double distance=INFINITY, measure=0.; int id=std::numeric_limits<int>::max(); };
struct Line {
  std::vector<Segment> segments;
  std::vector<int> order;
  std::vector<Node> nodes;
  double scale=1;
  Line(const double *vec,int n,bool build) {
    segments.reserve(n-1);
    double accum=0;
    for(int i=0;i<n-1;i++) {
      auto a=vec+2*i, b=a+2;
      const double x=b[0]-a[0], y=b[1]-a[1], len=std::sqrt(x*x+y*y);
      scale=std::max({scale,std::abs(a[0]),std::abs(a[1]),std::abs(b[0]),std::abs(b[1])});
      segments.push_back({a[0],a[1],b[0],b[1],x,y,x*x+y*y,len,accum,i});
      accum+=len;
    }
    if(build) {
      for(int i=0;i<n-1;i++) order.push_back(i);
      nodes.reserve(2*order.size());
      split(0,n-1);
    }
  }
  int split(int first,int last) {
    Node d{{},first,last,-1,-1};
    for(int i=first;i<last;i++) d.box.add(segments[order[i]]);
    int pos=static_cast<int>(nodes.size());nodes.push_back(d);
    if(last-first>8) {
      const bool y=(d.box.hy-d.box.ly)>(d.box.hx-d.box.lx);
      int mid=(first+last)/2;
      std::nth_element(order.begin()+first,order.begin()+mid,order.begin()+last,
        [&](int i,int j) {
          const auto &a=segments[i], &b=segments[j];
          double u=y?a.ay+a.by:a.ax+a.bx,v=y?b.ay+b.by:b.ax+b.bx;
          return u<v || (u==v && i<j);
        });
      nodes[pos].left=split(first,mid); nodes[pos].right=split(mid,last);
    }
    return pos;
  }
  static void consider(const XY &q, const Segment &s, Hit &h) {
    const double x=q.x-s.ax, y=q.y-s.ay;
    const double t=s.n==0?0.:std::clamp((x*s.x+y*s.y)/s.n,0.,1.);
    double d;
    if(t==0.) d=std::sqrt(x*x+y*y);
    else if(t==1.) {
      const double xx=q.x-s.bx, yy=q.y-s.by;
      d=std::sqrt(xx*xx+yy*yy);
    } else {
      // Algebraic distance to the supporting line; same expression for both paths.
      d=std::abs((x*s.y-y*s.x)/s.n)*s.len;
    }
    if(d<h.distance || (d==h.distance&&s.id<h.id)) h={d,s.start+t*s.len,s.id};
  }
  void search(int i,double b,const XY &q,double pad,Hit &h) const {
    // Small outward tolerance avoids taking rounded near-ties as strict
    // rejections. It is not a proof of the full IEEE implementation.
    const double limit=h.distance+pad;
    if(b>limit*limit)return;
    const auto &d=nodes[i];
    if(d.left<0) {
      for(int j=d.first;j<d.last;j++) consider(q,segments[order[j]],h);
    } else {
      double a=nodes[d.left].box.min2(q), b=nodes[d.right].box.min2(q);
      if(a<=b) {search(d.left,a,q,pad,h);search(d.right,b,q,pad,h);}
      else {search(d.right,b,q,pad,h);search(d.left,a,q,pad,h);}
    }
  }
  void query(const double *q,int n,int method,double *m,int *ids) const {
    int prev=-1;
    for(int i=0;i<n;i++) {
      XY p{q[2*i],q[2*i+1]}; Hit h;
      if(method==0) for(const auto &s:segments) consider(p,s,h);
      else {
        if(method==2 && prev>=0)consider(p,segments[prev],h);
        const double pad=4096*std::numeric_limits<double>::epsilon()*
          std::max({scale,std::abs(p.x),std::abs(p.y)});
        search(0,nodes[0].box.min2(p),p,pad,h);
      }
      m[i]=h.measure; ids[i]=prev=h.id;
    }
  }
};
extern "C" {
void *make_line(const double *v,int n,int build) {
  if(n<2)return nullptr;
  return new Line(v,n,build!=0);
}
void dispose_line(void *line) {delete static_cast<Line*>(line);}
void query_line(void *line,const double *q,int n,int method,double *m,int *ids) {
  static_cast<Line*>(line)->query(q,n,method,m,ids);
}
}
