"""Measure full cached CPU decode, not just replay of already-computed scores."""
import ctypes as C
from pathlib import Path
import time
import numpy as np
import onnxruntime as ort
from tokenizers import Tokenizer
import torch
torch.set_num_threads(1)
torch.set_num_interop_threads(1)

sp=ort.SessionOptions()
sp.intra_op_num_threads=1
sp.inter_op_num_threads=1
sp.log_severity_level=3
s=ort.InferenceSession("model.onnx",sess_options=sp,providers=["CPUExecutionProvider"])
tokenizer=Tokenizer.from_file("tokenizer.json")
past_names=[i.name for i in s.get_inputs() if i.name.startswith("past")]
driver=C.CDLL(str(Path("mask-api.so").resolve())).guarded_mask
driver.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int]
driver.restype=None
prompts=[
    "A historian and a botanist set out to identify the plants growing beside an abandoned canal.",
    "A team of programmers tested the database on three machines and found that the slowest query",
    "The construction workers arrived before dawn, hoping to finish the bridge while the tide was out.",
]
def decode(text,fast,seed):
    rng=np.random.default_rng(seed)
    pre=tokenizer.encode(text).ids
    past=[np.zeros((1,12,0,64),np.float32) for _ in past_names]
    y=np.empty((1,50257),np.float32)
    def forward(token,i,past):
        args=dict(zip(past_names,past))
        args["input_ids"]=np.array([[token]],np.int64)
        args["position_ids"]=np.array([[i]],np.int64)
        args["attention_mask"]=np.ones((1,i+1),np.int64)
        return s.run(None,args)
    for i,token in enumerate(pre[:-1]):
        _,*past=forward(token,i,past)
    token=pre[-1]; tokens=[]; cut_ns=0
    t0=time.perf_counter_ns()
    for i in range(len(pre)-1,len(pre)-1+24):
        logits,*past=forward(token,i,past)
        x=logits.reshape(1,-1)
        c0=time.perf_counter_ns()
        if fast:
            driver(x.ctypes.data,y.ctypes.data,1,y.shape[1],50)
            out=y[0]
        else:
            z=torch.from_numpy(x)
            out=z.masked_fill(z<torch.topk(z,50)[0][:,-1:],float("-inf")).numpy()[0]
        cut_ns+=time.perf_counter_ns()-c0
        ids=np.flatnonzero(np.isfinite(out))
        vals=out[ids].astype(np.float64)
        w=np.exp(vals-vals.max())
        token=int(rng.choice(ids,p=w/w.sum()))
        tokens.append(token)
    return tokens,(time.perf_counter_ns()-t0)/len(tokens)/1e6,cut_ns/len(tokens)/1e3

times=[[],[]];cuts=[[],[]]
decode(prompts[0],False,2)
for j in range(6):
    i=j%len(prompts); txt=prompts[i]; outs={}
    for fast in (j%2,1-j%2):
        ids,ms,us=decode(txt,fast,6820+j)
        times[fast].append(ms);cuts[fast].append(us);outs[fast]=ids
    assert outs[0]==outs[1]
    print(j,"stock/guard ms per token",round(times[0][-1],4),round(times[1][-1],4),flush=True)
print("144 generated IDs matched; median ms per cached generated token", *np.median(times,axis=1))
print("median mean filter microseconds within same loop", *np.median(cuts,axis=1))
