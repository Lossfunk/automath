from pathlib import Path
s=Path('scan.cpp').read_text()
s=s.replace('struct Query {int o,start,span,wait;};','struct Query {int o,start,span,wait;std::vector<Pair> access;};')
s=s.replace('for(auto& [o,s,t,w]:p.qs)if(!(rd>>o>>s>>t>>w))','for(auto& [o,s,t,w,walk]:p.qs)if(!(rd>>o>>s>>t>>w))')
s=s.replace(' st[q.o]=q.start;',' st[q.o]=q.start;\n for(auto [j,w]:q.access)st[j]=std::min(st[j],q.start+w);')
s=s.replace(' z.stops[q.o].base=q.start;',' z.stops[q.o].base=q.start;\n for(auto [j,w]:q.access)z.stops[j].base=std::min(z.stops[j].base,q.start+w);')
s=s.replace('  std::fill_n(st.begin()+q.o*B,B,q.start);','  for(auto [j,w]:q.access)std::fill_n(st.begin()+j*B,B,q.start+w);\n  std::fill_n(st.begin()+q.o*B,B,q.start);')
# The selected methods never use the heap router, but keep its seeding correct.
s=s.replace('  st[q.o]=q.start;todo.push({q.start,q.o});','  st[q.o]=q.start;\n  for(auto [i,w]:q.access)st[i]=std::min(st[i],q.start+w);\n  for(int i=0;i<p.ns;++i)if(st[i]<INF)todo.push({st[i],i});')
assert 'access' in s
Path('with_access.cpp').write_text(s)
