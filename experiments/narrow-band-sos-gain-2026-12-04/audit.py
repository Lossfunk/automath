"""Gain/shape diagnostics; extracted poles and zeros are for real SOS rows."""
import math
import warnings
import numpy as np
import scipy
from scipy import signal

def split_zpk(sos):
    zs,ps=[],[]
    mant,expo=1.,0
    for row in sos:
        peak=np.max(np.abs(row[:3]))
        if not np.isfinite(peak) or peak==0:
            raise ValueError('need nonzero finite numerator in every section')
        _, e=np.frexp(peak)
        scaled=np.ldexp(row[:3],-e)
        if np.any((scaled==0)&(row[:3]!=0)):
            raise ValueError('section span too wide to normalize without zeroing a coefficient')
        z,p,k=signal.tf2zpk(scaled,row[3:])
        zs.extend(z); zs.extend([0]*(2-len(z)))
        ps.extend(p); ps.extend([0]*(2-len(p)))
        mant,e2=math.frexp(mant*float(k))
        expo+=int(e)+e2
    return np.array(zs),np.array(ps),mant,expo

def balanced(sos):
    """Simple incumbent workaround: redistribute the known represented gain."""
    v=sos.copy()
    peak=np.max(np.abs(v[:,:3]),axis=1)
    if np.any(peak==0): raise ValueError('lost gain cannot be redistributed')
    g=np.exp(np.mean(np.log(peak)))
    v[:,:3]=(v[:,:3]/peak[:,None])*g
    return v

def center(w1,w2,fs):
    q=np.sqrt(np.tan(np.pi*w1/fs)*np.tan(np.pi*w2/fs))
    return fs/np.pi*np.arctan(q)

def recover_center(n,w1,w2,fs):
    """Butterworth only: the passband center is unity in the exact design."""
    z,p,_=signal.butter(n,(w1,w2),'bandpass',fs=fs,output='zpk')
    u=signal.zpk2sos(z,p,1.0)
    f0=center(w1,w2,fs)
    for row in u:
        _,h=signal.freqz(row[:3],row[3:],worN=[f0],fs=fs)
        row[:3]/=abs(h[0])
    return u

def distribute_log(n,w1,w2,fs):
    """Independent known-gain route using root factors and log sums."""
    z,p,_=signal.butter(n,(w1,w2),'bandpass',fs=fs,output='zpk')
    u=signal.zpk2sos(z,p,1.)
    x=np.exp(2j*np.pi*center(w1,w2,fs)/fs)
    g=np.exp((math.fsum(np.log(abs(x-p)))-math.fsum(np.log(abs(x-z))))/len(u))
    u[:,:3]*=g
    return u

def ideal(n,w1,w2,fs,f):
    a,b=np.tan(np.pi*np.array([w1,w2])/fs)
    w=np.tan(np.pi*f/fs)
    with np.errstate(divide='ignore'):
        y=np.abs((w*w-a*b)/((b-a)*w))
        return np.exp(-.5*np.logaddexp(0,2*n*np.log(y)))

def coverage(s):
    return [sum(abs(s-a)<1e-6) for a in (-1,0,1)]

def db(f): return 20*np.log10(f)

def root_demo(n,w1,w2,fs,raw=None):
    w0=center(w1,w2,fs)
    src=signal.butter(n,(w1,w2),'bandpass',fs=fs,output='sos')
    f=np.linspace(w1-(w2-w1),w2+(w2-w1),1001)
    _,ref=signal.freqz_sos(src,worN=f,fs=fs)
    expected=signal.butter(n,(w1,w2),'bandpass',fs=fs,output='zpk')[0]
    variants={}
    with warnings.catch_warnings():
        warnings.simplefilter('ignore',signal.BadCoefficients)
        variants['stock']=signal.sos2zpk(src)
        variants['balanced']=signal.sos2zpk(balanced(src))
    z,p,m,e=split_zpk(src)
    variants['separated']=(z,p,math.ldexp(m,e))
    print('root demo',n,w1,w2,fs,'true counts',coverage(expected),flush=True)
    for mode,(z,p,k) in variants.items():
        _,h=signal.freqz_zpk(z,p,k,worN=f,fs=fs)
        _,hc=signal.freqz_zpk(z,p,k,worN=[w0],fs=fs)
        print(mode,'counts -1 0 +1',coverage(z),'center dB',float(db(abs(hc[0]))),'magnitude abs error',np.max(abs(abs(h)-abs(ref))),flush=True)
        if mode!='stock': assert coverage(z)==coverage(expected)
        if raw is not None:
            ss=signal.zpk2sos(z,p,k)
            yy=signal.sosfilt(ss,raw)
            ref_signal=signal.sosfilt(src,raw)
            print(mode,'ECG reconstruction relative RMS error',np.linalg.norm(yy[-36000:]-ref_signal[-36000:])/np.linalg.norm(ref_signal[-36000:]),flush=True)
    return src

def high_demo(x):
    fs=360; f1=59.8; f2=60.2
    for n in (4,80,144):
        f0=center(f1,f2,fs)
        s=signal.butter(n,(f1,f2),'bandpass',fs=fs,output='sos')
        p=recover_center(n,f1,f2,fs)
        f=np.linspace(59.6,60.4,2001)
        truth=ideal(n,f1,f2,fs,f)
        _,h=signal.freqz_sos(s,worN=f,fs=fs)
        _,v=signal.freqz_sos(p,worN=f,fs=fs)
        print('center fix',n,'stock b0',s[0,0],'stock max magnitude',np.max(abs(h)),
              'shape error',np.max(abs(abs(v)-truth)),flush=True)
        assert np.max(abs(abs(v)-truth))<3e-7
        q=distribute_log(n,f1,f2,fs)
        _,w=signal.freqz_sos(q,worN=f,fs=fs)
        print('log gain baseline shape error',np.max(abs(abs(w)-truth)),flush=True)
        assert np.max(abs(abs(w)-truth))<3e-7
        if n!=144: continue
        # A narrow-band analysis, not medical interpretation or a recommendation.
        best=signal.sosfilt(p,x)
        stock=signal.sosfilt(s,x)
        rival=signal.sosfilt(q,x)
        print('ECG 144 log gain relative difference',np.linalg.norm(rival-best)/np.linalg.norm(best),flush=True)
        assert np.all(np.isfinite(best)) and np.all(np.isfinite(rival))
        tail=slice(-36000,None)
        k=np.arange(len(x))[tail]
        c=np.exp(-2j*np.pi*60*k/fs)
        for name,v in [('input',x),('stock',stock),('normalized',best),('log gain',rival)]:
            rms=np.sqrt(np.mean(v[tail]**2))
            line=abs(np.sum(v[tail]*c))*2/len(k)
            print('ECG 144',name,'rms mV',rms,'60 Hz amplitude mV',line,flush=True)

def float32_demo(x):
    fs=360; f1=59.8; f2=60.2; n=20
    s=signal.butter(n,(f1,f2),'bandpass',fs=fs,output='sos')
    f=np.linspace(59.6,60.4,2001)
    wanted=ideal(n,f1,f2,fs,f)
    orig=signal.sosfilt(s,x)[-36000:]
    for name,v in [('stock',s),('balance before cast',balanced(s)),
                   ('center before cast',recover_center(n,f1,f2,fs))]:
        v=v.astype(np.float32)
        xx=x.astype(np.float32)
        _,h=signal.freqz_sos(v,worN=f,fs=fs)
        out=signal.sosfilt(v,xx)[-36000:]
        rel=np.linalg.norm(out-orig)/np.linalg.norm(orig)
        print('float32 ECG 20',name,'b0',float(v[0,0]),'magnitude error',np.max(abs(abs(h)-wanted)),'relative RMS error',rel,flush=True)
        if name=='stock': assert not np.any(out)
        else: assert rel<.01

if __name__=='__main__':
    print('SciPy',scipy.__version__,'NumPy',np.__version__,flush=True)
    with np.load('ecg.dat') as d:
        x=d['ecg'].astype(float)
    x=(x-1024)/200
    print('ECG count',len(x),flush=True)
    root_demo(4,.1000,.1001,2)
    root_demo(4,59.99,60.01,360,x)
    root_demo(4,59.,61.,360)
    high_demo(x)
    float32_demo(x)
