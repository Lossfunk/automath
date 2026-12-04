"""One fresh process per method, imports included in peak RSS."""
import hashlib, resource, sys, time
from bench import parse
from mesh_count import count
case,method=sys.argv[1:]
nodes,edges=parse('data/'+case+'.m')
start=time.perf_counter()
x=count(nodes,edges,method)
print(case,method,time.perf_counter()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    len(str(x)),hashlib.sha256(str(x).encode()).hexdigest())
