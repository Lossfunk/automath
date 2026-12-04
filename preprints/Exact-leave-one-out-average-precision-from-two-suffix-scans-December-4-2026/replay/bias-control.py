import json
import numpy as np
from sklearn.metrics import average_precision_score as AP
from replay import Plan,interval
from fractions import Fraction
import warnings
def exact(y,s):
    distinct=sorted(set(s),reverse=True)
    p=0;n=0;value=Fraction(0)
    for t in distinct:
        other=[int(yi) for xi,yi in zip(s,y) if xi==t]
        p+=sum(other);n+=len(other)
        value+=Fraction(sum(other)*p,n)
    return value/p if p else Fraction(0)
def main():
    rng=np.random.default_rng(7512)
    found=None
    trials=0
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='No positive class found')
        for _ in range(220):
            n=int(rng.integers(5,13)); y=rng.integers(0,2,n,dtype=np.int32)
            x=rng.integers(0,5,n);z=rng.integers(0,5,n)
            if not 1<y.sum()<n-1:continue
            a,b=Plan(y,x),Plan(y,z)
            jf=a.jack(True)-b.jack(True)
            for i in range(n):
                ix=[j for j in range(n) if i!=j]
                want=exact(y[ix],x[ix])-exact(y[ix],z[ix])
                assert abs(float(want)-jf[i])<5e-15
                trials+=1
            if found is None:
                d=rng.integers(0,n,(999,n),dtype=np.int64)
                sboot=np.array([AP(y[i],x[i])-AP(y[i],z[i]) for i in d]);sobs=AP(y,x)-AP(y,z)
                nb=a.boot(d)-b.boot(d);no=a.point()-b.point()
                s=interval(jf,sboot,sobs);t=interval(jf,nb,no)
                if s[1]!=t[1] and np.all(np.isfinite(s[0])) and np.all(np.isfinite(t[0])) and np.max(abs(s[0]-t[0]))>1e-5:
                    assert np.max(abs(sboot-nb))<5e-15
                    found={"sample":y.tolist(),"a":x.tolist(),"b":z.tolist(),"draws":len(d),
                           "stock_counts":s[1],"native_counts":t[1],"stock_ci":s[0].tolist(),
                           "native_ci":t[0].tolist(),"max_difference":float(np.max(abs(sboot-nb)))}
            a.close();b.close()
    assert found
    print("Independent Fraction check for",trials,"paired leave-one-out values")
    print(json.dumps(found))
if __name__=='__main__':main()
