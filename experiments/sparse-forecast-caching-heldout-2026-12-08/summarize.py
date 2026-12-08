import csv, collections, statistics as st
names=('brightkite','citi','xalanc')
group={'lru':'no_advice','srrip':'no_advice','lfu':'no_advice','marker':'no_advice',
'ours':'tolerant','erasure':'same_budget','pmarker':'same_budget','active':'active',
'guard':'same_budget','blind':'same_budget','belady':'offline','oracle':'oracle'}
def parse(name):
    cfg=collections.defaultdict(list)
    with open(name+'.csv') as f:
        for r in csv.DictReader(f):
            if not r.get('window_sizes'):continue
            key=(r['policy'],*(int(r[x]) for x in ('model','W','param','budget')))
            row={k:int(v) for k,v in r.items() if k not in ['policy','miss_windows','window_sizes']}
            row['miss_windows']=list(map(int,filter(None,r['miss_windows'].split(';'))))
            row['window_sizes']=list(map(int,filter(None,r['window_sizes'].split(';'))))
            cfg[key].append(row)
    return {k:v for k,v in cfg.items() if len(v)==(1 if k[0] in ['lru','lfu','srrip','belady'] else 5)}
def ave(rows,key):return st.mean(r[key] for r in rows)
def tag(k):
    if k[0]=='guard' and k[-1]==100:return 'full_price'
    if k[0] in ['oracle','ours_exact']:return f'{k[0]}{k[-1]}'
    return group[k[0]]
def quantile(v,prob):
    v=sorted(v)
    return v[min(len(v)-1,max(0,int(prob*len(v)+.999999)-1))]
def windows(v):
    s=v[0]['window_sizes']
    return [st.mean(x)/m for x,m in zip(zip(*(r['miss_windows'] for r in v)),s)]
for n in names:
    allx=parse(n)
    winners={}
    for k,v in sorted(allx.items()):
        g=tag(k)
        if g not in winners or ave(v,'validation_misses')<ave(winners[g][1],'validation_misses'):
            winners[g]=(k,v)
    print(n,len(allx))
    for g,(k,v) in sorted(winners.items()):
        q95=quantile(windows(v),.95)
        frac=ave(v,'test_calls')/ave(v,'test_n')
        err=ave(v,'outsideW')/max(1,ave(v,'present'))
        print(f'{g:12} {k!s:32} val={ave(v,"validation_misses"):8.1f} test={ave(v,"test_misses"):8.1f}/{ave(v,"test_n")} p95win={100*q95:6.2f}% calls={100*frac:6.2f}% out={100*err:6.2f}%')
    if all(k in winners for k in ['no_advice','same_budget','tolerant','active']):
        o=winners['tolerant'][1]
        hard=min([winners[g] for g in ['no_advice','same_budget','active']],key=lambda x:ave(x[1],'validation_misses'))
        hardtest=ave(hard[1],'test_misses')
        print('selected comparator',hard[0],'relative fewer', (hardtest-ave(o,'test_misses'))/hardtest,
            'paired p95 diff points',100*quantile([a-b for a,b in zip(windows(o),windows(hard[1]))],.95))
