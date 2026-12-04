"""Load the authors' original public research drive; no geodata is bundled."""
import zipfile,csv
from io import TextIOWrapper
import numpy as np
from pyproj import Transformer
from shapely import from_wkt,get_coordinates

def load():
    traj=list(csv.DictReader(open('gps_data.txt'),delimiter='\t'))
    q=np.asarray([(float(z['Longitude']),float(z['Latitude'])) for z in traj])
    route=list(csv.reader(open('ground_truth_route.txt'),delimiter='\t'))[1:]
    ids={r[0] for r in route}
    wanted={}
    with zipfile.ZipFile('road_network.zip') as f:
        name=next(n for n in f.namelist() if n.endswith('road_network.txt'))
        for r in csv.reader(TextIOWrapper(f.open(name)),delimiter='\t'):
            if r[0] not in ids: continue
            wanted[r[0]]=(r[1],r[2],get_coordinates(from_wkt(r[-1])))
    tr=Transformer.from_crs(4326,32610,always_xy=True)
    def project(v):
        return np.ascontiguousarray(np.column_stack(tr.transform(v[:,0],v[:,1])))
    route_xy=[]
    last_node=None
    worst=0.
    aliases=0
    for row in route:
        edge,direction=row[:2]
        a,b,v=wanted[edge]
        if direction=='0':
            a,b,v=b,a,v[::-1]
        elif direction!='1': raise ValueError(row)
        if last_node is not None:
            aliases+=int(a!=last_node)
            worst=max(worst,float(np.max(np.abs(v[0]-route_xy[-1][-1]))))
            assert np.array_equal(v[0],route_xy[-1][-1]), (edge,'discontinuous chain')
            v=v[1:]
        last_node=b
        route_xy.append(v)
    v=project(np.concatenate(route_xy))
    print('GPS samples:',len(q),'directed network edges:',len(route),'route segments:',len(v)-1,
          'node-ID aliases:',aliases,'endpoint mismatch in degrees:',worst,flush=True)
    return v,project(q)
