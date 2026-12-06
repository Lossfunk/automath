import random,subprocess,statistics,sys
rows={}
rnd=random.Random(1206)
m1=['native','off','peaks','hist','suffix']
mj=['j-native','j-off','j-joint','j-jband']
spec=[(k,m) for k in (1,4,16,32) for m in m1]+[(k,m) for k in (4,8) for m in mj]
for k,m in spec:
    subprocess.run([sys.executable,'bench.py',m,str(k),'2GB'],check=True,capture_output=True,text=True)
for i in range(3):
    order=spec[:];rnd.shuffle(order)
    for k,m in order:
        r=subprocess.run([sys.executable,'bench.py',m,str(k),'2GB'],check=True,capture_output=True,text=True)
        assert len(r.stdout.splitlines())==1,r.stdout
        row=r.stdout.strip().split()
        assert row[2]!='OOM',r.stdout
        assert row[0]==m and int(row[1])==k
        rows.setdefault((k,m),[]).append(row)
        print(i,r.stdout.strip(),flush=True)
same={}
for (k,m),xs in sorted(rows.items()):
    same.setdefault((m.startswith('j-'),k),set()).update(x[-1] for x in xs)
    tm,buf,tmp,rss=[statistics.median(float(x[i]) for x in xs) for i in (3,4,5,6)]
    print(f"MEDIAN {m} {k} {tm*1000:.2f}ms {buf/1048576:.2f}MiB-buffer {tmp/1048576:.2f}MiB-temp {rss/1024:.2f}MiB-RSS")
assert all(len(s)==1 for s in same.values()),same
print('All matched output digests agree over',len(same),'widths and all replicates')
