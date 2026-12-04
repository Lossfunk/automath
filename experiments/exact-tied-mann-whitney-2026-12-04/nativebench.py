"""Matched native dense and grouped end-to-end benchmark, including score encoding."""
from exact import test, blocks
from ctypes import CDLL, POINTER, c_int, c_double
from pathlib import Path
from statistics import median
from subprocess import run
from time import perf_counter_ns
import json
from random import Random

def native():
    run(['cc','-O3','-Wall','-Wextra','-shared','-fPIC','shift.c','-o','shift.so'],check=True)
    f=CDLL(str(Path('shift.so').resolve())).shift
    f.argtypes=[POINTER(c_int),c_int,c_int,c_int,POINTER(c_double)]
    def calc(x,y):
        g,k,s,_=blocks(x,y)
        a=[w for w,m in g for _ in range(m)]
        z=(c_double*3)()
        rc=f((c_int*len(a))(*a),len(a),k,s,z)
        if rc: return None, None
        return min(1,2*min(z[0],z[1])),int(z[2])
    return calc

def main():
    calc=native()
    cases=json.load(open('cases-fast.json'))
    rng=Random(2046)
    for k in (32,64):
        raw=rng.sample(range(8*k),2*k)
        cases.append(dict(k=k,trial='untied',x=raw[:k],y=raw[k:]))
    for row in cases:
        k,trial,x,y=[row[f] for f in ('k','trial','x','y')]
        ts,ns=[],[]
        p=test(x,y); c,bytes_=calc(x,y)
        if c is not None:
            assert abs(c-float(p))<2e-12*max(float(p),1e-180),(k,trial,p,c)
        for _ in range(5):
            start=perf_counter_ns(); test(x,y); ts.append(perf_counter_ns()-start)
            start=perf_counter_ns(); calc(x,y); ns.append(perf_counter_ns()-start)
        g,q,s,_=blocks(x,y)
        print(json.dumps(dict(k=k,trial=trial,levels=len(g),p=float(p),denseBytes=bytes_,groupedMs=median(ts)/1e6,nativeMs=median(ns)/1e6 if c is not None else None)),flush=True)
if __name__=='__main__': main()
