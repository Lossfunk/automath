from pathlib import Path
for name in ['Full','Triple']:
    ns='Exact'+name
    file=Path(ns+'Data.lean')
    s=file.read_text()
    head='import LocalLinear\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\nnamespace '+ns+'\n'
    def write(part,u,h=head):
        Path(ns+part+'.lean').write_text(h+u.strip()+'\nend '+ns+'\n')
    a=s.index('def identify0');b=s.index('def compressedFast0');c=s.index('def normalRead')
    write('Labels',s[s.index('def masks'):a])
    write('Locate',s[a:b])
    write('Columns',s[b:c])
    fields=['normalRead','normalFill','normalReal','normalTwice']
    from re import findall
    u=''
    for k,field in enumerate(fields):
        i=s.index('def '+field)
        j=s.index('def '+fields[k+1]) if k+1<len(fields) else s.index('end '+ns,i)
        rows=[(int(z),r) for z,r in findall(r'\| (\d+) => (\[[^\]]*\])',s[i:j])]
        if field=='normalFill':
            for z,r in rows:u+=f'def witness{z} : TriangleLocal.Chain := {r}\n'
            rows=[(z,f'witness{z}') for z,_ in rows]
        def tree(v):
            if not v:return '[]'
            if len(v)==1:
                z,r=v[0];return f'(if j = {z} then {r} else [])'
            m=len(v)//2
            return f'(if j < {v[m][0]} then '+tree(v[:m])+' else '+tree(v[m:])+')'
        u+=f'def {field} (j : Nat) : TriangleLocal.Chain := '+tree(rows)+'\n'
    write('NormalData',u)
