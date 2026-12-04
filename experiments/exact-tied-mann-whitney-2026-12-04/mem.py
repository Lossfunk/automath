"""Separate-process peak RSS; compile shift.so first with nativebench.py."""
import json, sys, resource
from pathlib import Path
from exact import blocks,test
from ctypes import CDLL, POINTER, c_double, c_int
case_id,mode=sys.argv[1:]
row=next(r for r in json.load(open('cases-fast.json')) if f"{r['k']}:{r['trial']}"==case_id)
x,y=row['x'],row['y']
if mode=='grouped':
    p=float(test(x,y))
elif mode=='native':
    f=CDLL(str(Path('shift.so').resolve())).shift
    f.argtypes=[POINTER(c_int),c_int,c_int,c_int,POINTER(c_double)]
    g,k,s,_=blocks(x,y)
    a=[w for w,m in g for _ in range(m)]
    z=(c_double*3)()
    if f((c_int*len(a))(*a),len(a),k,s,z): raise RuntimeError('allocation cap')
    p=min(1,2*min(z[0],z[1]))
else: raise ValueError(mode)
assert abs(p/row['p']-1)<2e-12
print(case_id,mode,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,"KiB peak RSS")
