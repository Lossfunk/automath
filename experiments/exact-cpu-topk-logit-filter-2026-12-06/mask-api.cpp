#define main compiled_bench_main
#include "bench.cpp"
#undef main
#include <memory>

// Single-threaded, contiguous float32 prototype. No mutation of the input.
// A real integration would register hardware/dtype dispatch in its own runtime.
extern "C" void guarded_mask(const float* in,float* out,int rows,int n,int k){
  Work w(n,k,false);
  for(int row=0;row<rows;row++){
    auto x=in+(size_t)row*n;
    filter(x,out+(size_t)row*n,n,w.guarded(x,n,k));
  }
}
