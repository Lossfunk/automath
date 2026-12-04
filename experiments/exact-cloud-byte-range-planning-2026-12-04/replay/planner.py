from collections import deque
from itertools import accumulate

def cost(groups):
    return sum(b-a for a,b in groups)

def greedy(A,lim,gap):
    groups=[]
    for a,b in A:
        if not groups or a-groups[-1][1]>gap or b-groups[-1][0]>lim:
            groups.append((a,b))
        else:
            groups[-1]=(groups[-1][0],b)
    return groups

def scalar(A, lim, price, sign):
    # sign +1: fewest requests among winners; sign -1: most requests.
    n=len(A); dp=[0]*(n+1); K=[0]*(n+1); prev=[-1]*(n+1)
    Q=deque()
    for i,(a,b) in enumerate(A,1):
        key=(dp[i-1]-a, sign*K[i-1])
        while Q and key<=Q[-1][0]: Q.pop()
        Q.append((key,i-1))
        while Q and b-A[Q[0][1]][0]>lim: Q.popleft()
        assert Q
        u,j=Q[0]; dp[i]=u[0]+b+price; K[i]=K[j]+1;prev[i]=j
    cuts=set()
    j=n
    while j:
        cuts.add(j);j=prev[j]
    return dp[-1],K[-1],cuts

def fixed(objs,lim,k):
    lo=0; hi=sum(A[-1][1]-A[0][0] for A in objs)+1
    while lo<hi:
        p=(lo+hi)//2
        c=sum(scalar(A,lim,p,+1)[1] for A in objs)
        if c<=k: hi=p
        else: lo=p+1
    P=lo
    mins=[scalar(A,lim,P,+1) for A in objs]
    maxs=[scalar(A,lim,P,-1) for A in objs]
    K0=sum(x[1] for x in mins);K1=sum(x[1] for x in maxs)
    assert K0<=k<=K1,(P,K0,k,K1)
    assert all(a[0]==b[0] for a,b in zip(mins,maxs))
    d=K1-K0;t=k-K0
    l=h=old=0
    output=[]
    for A,(_,_,cs),(_,_,ct) in zip(objs,mins,maxs):
        i=0; groups=[]
        for j in range(1,len(A)+1):
            l+=(j in cs);h+=(j in ct)
            r=l if not d else ((d-t)*l+t*h)//d
            assert old<=r<=old+1
            if r!=old:
                groups.append((A[i][0],A[j-1][1]))
                i=j
            old=r
        assert i==len(A)
        assert all(b-a<=lim for a,b in groups)
        output.append(groups)
    assert k==sum(map(len,output))
    assert sum(map(cost,output))+P*k==sum(a[0] for a in mins)
    return output

def exhaustive_greedy(objs,lim,k):
    frontier={0:(0,[])}
    for A in objs:
        gaps={0}|{i[0]-j[1] for j,i in zip(A,A[1:])}
        o={}
        for g in gaps:
            G=greedy(A,lim,g)
            ck=len(G); c=cost(G)
            if ck not in o or c<o[ck][0]:o[ck]=(c,G)
        nxt={}
        for ca,(a,x) in frontier.items():
            for cb,(b,y) in o.items():
                ck=ca+cb;v=a+b
                if ck<=k and (ck not in nxt or v<nxt[ck][0]):nxt[ck]=(v,x+[y])
        frontier=nxt
    return min(frontier.values(),key=lambda x:x[0])

def oracle(objs,lim,k):
    states={0:0}
    for A in objs:
        n=len(A); prev=[0]+[None]*n; F={}
        for t in range(1,min(k,n)+1):
            nxt=[None]*(n+1)
            for j in range(1,n+1):
                for i in reversed(range(j)):
                    span=A[j-1][1]-A[i][0]
                    if span>lim:break
                    if prev[i] is not None:
                        cand=prev[i]+span
                        if nxt[j] is None or cand<nxt[j]:nxt[j]=cand
            if nxt[n] is not None:F[t]=nxt[n]
            prev=nxt
        new={}
        for a,va in states.items():
            for b,vb in F.items():
                if a+b<=k: new[a+b]=min(va+vb,new.get(a+b,va+vb))
        states=new
    return states[k]
