import cupy as cp
from cupyx.scipy.signal import correlate, correlation_lags
import numpy as np
print(cp.__version__, cp.cuda.runtime.getDeviceCount())
for n,m in ((3,2),(2,4),(4,2),(3,3),(3,4),(1001,1000)):
    r=np.random.default_rng(27023)
    x=r.integers(-3,4,n); y=r.integers(-3,4,m)
    wanted=np.correlate(x,y,'full')[(m-1)//2:(m-1)//2+n]
    labels=cp.asnumpy(correlation_lags(n,m,mode='same'))
    for mode in ('fft','direct','auto'):
        try: got=cp.asnumpy(correlate(cp.asarray(x),cp.asarray(y),mode='same',method=mode))
        except NotImplementedError as e:
            print(n,m,mode,'not implemented',e); continue
        print(n,m,mode,'scores match',np.array_equal(got,wanted),'label displacement',np.unique(labels-(np.arange(n)-m//2)).tolist())
