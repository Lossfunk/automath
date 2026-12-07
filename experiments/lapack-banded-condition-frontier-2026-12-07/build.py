import re
from pathlib import Path

for variant, ending in [('stock','REF'),('patched','FAR')]:
    external = "LSAME IDAMAX DASUM DDOT DLAMCH DAXPY DSCAL DTBSV XERBLA DLACN2 DRSCL DLANTB".split()
    names = {n:'SCIPY_'+n for n in external}
    names.update({n:n+ending for n in ['DLATBS','DPBCON','DTBCON']})
    for name in ('dlatbs','dpbcon','dtbcon'):
        source=Path(name+('-patched' if name=='dlatbs' and variant=='patched' else '')+'.f').read_text()
        # Fixed source extended length enabled only in the local build because of the symbol prefix.
        out='\n'.join(line if line.startswith('*') else re.sub(r'\b[A-Z][A-Z0-9]+\b',lambda m:names.get(m[0],m[0]),line) for line in source.splitlines())+'\n'
        Path(name+'-'+variant+'.f').write_text(out)
