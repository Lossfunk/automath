#define main median_main
#include "median.cpp"
#undef main
#include <random>
static void covered(const Group& g,I t,Z c,const Z& N){
 auto [w,z]=enclosing(g,t);
 require(z.l>0);
 require(Z(w.l)*N <= c*Z(z.h));
 require(c*Z(z.l) <= Z(w.h)*N);
}
int main(int argc,char** argv) {
 if(argc!=2)return 2;
 U hist=0,resamples=0,checks=0,random=0,large=0,ambiguous=0;
 for(U n:{2,4,6})for(U a=0;a<=n;++a)for(U b=0;b<=n-a;++b){
  vector<I> x(n,11); std::fill_n(x.begin(),a,0);std::fill_n(x.begin()+a,b,3);
  State s(x);
  std::map<I,U> mass;U count=s.N.get_ui();
  for(U j=0;j<count;++j){
   auto q=j;vector<I> y(n);
   for(auto& z:y){z=x[q%n];q/=n;}
   std::sort(y.begin(),y.end());++mass[y[n/2-1]+y[n/2]];
  }
  for(I t=-1;t<=23;++t) {
   U c=0;
   for(auto [z,k]:mass)if(z<=t)c+=k;
   require(s.cdf(t)==c);
   covered(s,t,c,s.N);
   if(decision(enclosing(s,t),c,count)==0)++ambiguous;
   ++checks;
  }
  require(run(x,"bounded").ends==s.direct());
  ++hist;resamples+=count;
 }
 std::mt19937_64 rng(20261206);
 for(int f=0;f<20;++f){
  vector<I> x(2*(1+rng()%300));
  for(auto& a:x)a=I(rng()%301)-150;
  State s(x);
  for(I t=-310;t<=310;t+=17){covered(s,t,s.cdf(t),s.N);++random;}
  require(run(x,"bounded").ends==s.direct());
 }
 // Large, concentrated population and endpoints where conditional pieces
 // are tiny. Clock this separately from the Danish benchmark.
 vector<I> x(10000,0);x.front()=-22;x.back()=41;
 State s(x);
 for(I t:{-45,-44,-22,-21,-1,0,1,19,40,41,82,83}){covered(s,t,s.cdf(t),s.N);++large;}
 require(run(x,"bounded").ends==s.direct());
 std::ifstream in(argv[1]);x.clear();for(I a;in>>a;)x.push_back(a);
 State dan(x);
 auto [a,b]=run(x,"bounded").ends;
 for(I t:{a-1,a,b-1,b}) covered(dan,t,dan.cdf(t),dan.N);
 Group tight({0,0,1,1,2,4});
 require(decision(enclosing(tight,0),4672,46656)==0);
 // Handler must fall back on a deliberately bad floating proposal; the
 // actual posterior certificate never promotes an undecided inequality.
 auto f=guarded_proposal(tight,99,101);
 require(f.fallback);
 require(f.ends==State(tight).direct());
 std::cout<<hist<<" histograms "<<resamples<<" labeled resamples "<<checks<<" exact CDF checks, "
  <<random<<" signed random thresholds, "<<large<<" max-size checks, 4 Danish checks and "
  <<ambiguous<<" exact-cutoff ambiguity checks\n";
}
