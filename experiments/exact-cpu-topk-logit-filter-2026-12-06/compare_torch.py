from pathlib import Path
import ctypes as C
import statistics
import time
import numpy as np
import torch
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
print("PyTorch",torch.__version__, "threads",torch.get_num_threads())
f=C.CDLL(str(Path("mask-api.so").resolve())).guarded_mask
f.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int]
f.restype=None

def test(x,k,reps):
    r,n=x.shape
    y=torch.empty_like(x); v=torch.empty((r,k))
    ids=torch.empty((r,k),dtype=torch.int64)
    mask=torch.empty_like(x,dtype=torch.bool); eager=torch.empty_like(x)
    def stock():
        return x.masked_fill(x<torch.topk(x,k)[0][:,-1:],float("-inf"))
    def prealloc():
        torch.topk(x,k,out=(v,ids))
        torch.lt(x,v[:,-1:],out=mask)
        eager.copy_(x).masked_fill_(mask,float("-inf"))
        return eager
    def fused():
        f(x.data_ptr(), y.data_ptr(), r,n,k)
        return y
    assert torch.equal(stock().view(torch.int32),fused().view(torch.int32))
    if reps==0:return
    times=[[] for _ in range(3)]
    ops=[stock,prealloc,fused]
    for rnd in range(9):
        for j in range(3):
            i=(rnd+j)%3; op=ops[i]
            for _ in range(4):op()
            t=time.perf_counter_ns()
            for _ in range(reps):op()
            times[i].append((time.perf_counter_ns()-t)/reps/r/1000)
    print((r,n),k,'eager / preallocated / guarded µs per row',
          *[round(statistics.median(t),3) for t in times],flush=True)

x=torch.from_numpy(np.fromfile("logits.f32",dtype="<f4").reshape(-1,50257))
test(x,50,6)
test(x[-1:],50,800)
g=torch.Generator().manual_seed(19317)
for i in range(72):
    t=torch.randn(3, 4096+(i*911)%45397, generator=g)
    k=1+(i*53)%540
    if i%3==0:t.round_()
    if i%5==0:t[0,:k+2] = float("nan")
    if i%7==0:t[1,::17] = float("inf")
    if i%11==0:t[2,::31] = -float("inf")
    test(t,k,0)
print("216 additional masked rows bit-identical (ties, infinities, NaNs, fallback sizes)")
