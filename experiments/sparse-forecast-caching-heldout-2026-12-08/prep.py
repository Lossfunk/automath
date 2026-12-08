"""Stream the pinned upstream csv traces to packed signed 32-bit set/page IDs."""
import array, pathlib, subprocess, hashlib, sys
repo=pathlib.Path(__file__).parent/'upstream'
chosen=sys.argv[1:] or ['brightkite','citi','xalanc']
for name in chosen:
    ass, sets, am= (10,100,1) if name=='brightkite' else ((100,12,1) if name=='citi' else (16,2048,64))
    # Override the CPU set count only if upstream capacity units require it:
    # 2 MiB / 64-byte lines / 16 ways = 2048 sets.
    a=array.array('i'); ids={}; lengths=[]; hashes=[]
    groups=['all'] if am==1 else ['train','valid','test']
    for group in groups:
        p=f'traces/{name}/{name}_{group}.csv'
        proc=subprocess.Popen(['git','show',f'HEAD:{p}'],cwd=repo,stdout=subprocess.PIPE)
        n=0; h=hashlib.sha256()
        for line in proc.stdout:
            h.update(line)
            if not line.strip(): continue
            pc,page=map(bytes.strip,line.strip().split(b','))
            if am==1: bucket=int(pc); key=bucket,page
            else:
                addr=int(page,16)//64
                bucket=addr&(sets-1); key=bucket,addr
            if not 0<=bucket<sets: raise ValueError((bucket,sets))
            obj=ids.setdefault(key,len(ids))
            a.extend((bucket,obj)); n+=1
        if proc.wait()!=0 or not n: raise ValueError(p)
        lengths.append(n); hashes.append(h.hexdigest())
    if am==1: train=len(a)//4; valid=3*len(a)//8
    else: train=lengths[0]; valid=sum(lengths[:2])
    assert train<valid<len(a)//2
    with open(name+'.bin','wb') as f:
        array.array('i',(ass,sets,len(ids),train,valid,len(a)//2)).tofile(f)
        a.tofile(f)
    print(name,ass,sets,len(ids),train,valid,len(a)//2,hashes,flush=True)
