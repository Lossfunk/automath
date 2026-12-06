#define main median_cli_main
#include "median.cpp"
#undef main
int main(){
 unsigned long hist=0,resamples=0,thresholds=0;
 for(unsigned long n:{2,4,6})for(unsigned long a=0;a<=n;++a)for(unsigned long b=0;b<=n-a;++b){
  vector<I> x(n,11); std::fill_n(x.begin(),a,0);std::fill_n(x.begin()+a,b,3);
  auto s=State(x);
  std::map<I,unsigned long> mass;unsigned long count=s.N.get_ui();
  for(unsigned long j=0;j<count;++j){
   auto q=j; vector<I> y(n);
   for(auto& z:y){z=x[q%n];q/=n;}
   std::sort(y.begin(),y.end());++mass[y[n/2-1]+y[n/2]];
  }
  for(I t=-1;t<=23;++t){
   unsigned long c=0;
   for(auto [z,k]:mass) if(z<=t)c+=k;
   assert(s.cdf(t)==c);++thresholds;
  }
  assert(s.pairs()==s.direct());
  ++hist;resamples+=count;
 }
 std::cout<<hist<<" histograms "<<resamples<<" labeled resamples "<<thresholds<<" exact CDF checks\n";
}
