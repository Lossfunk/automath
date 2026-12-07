import re
from pathlib import Path
external = "DLATBS LSAME IDAMAX DASUM DDOT DLAMCH DAXPY DSCAL DTBSV XERBLA".split()
names = {name:'SCIPY_'+name for name in external}
for variant,which in [('stock','dlatbs-master.f'),('guarded','dlatbs-master-patched.f')]:
    p=Path(which).read_text()
    if variant=='guarded':
        decl="      INTEGER            HIT, BAD, ITST\n      COMMON /FRONT_COUNTS/ HIT, BAD\n"
        instrumented=p.replace("      TYPE( IEEE_ROUND_TYPE ) ROUNDMODE\n","      TYPE( IEEE_ROUND_TYPE ) ROUNDMODE\n"+decl,1)
        upper="                     ELSE\n                        I = IDAMAX( J-1, X, 1 )"
        lower="                  ELSE\n                     I = J + IDAMAX( N-J, X( J+1 ), 1 )"
        assert instrumented.count(upper)==instrumented.count(lower)==1
        instrumented=instrumented.replace(upper,
          """                        HIT = HIT+1
                        ITST = IDAMAX( J-1, X, 1 )
                        IF( XMAX.NE.ABS( X( ITST ) ) ) BAD = BAD+1
"""+upper)
        instrumented=instrumented.replace(lower,
          """                     HIT = HIT+1
                     ITST = J + IDAMAX( N-J, X( J+1 ), 1 )
                     IF( XMAX.NE.ABS( X( ITST ) ) ) BAD = BAD+1
"""+lower)
        q='\n'.join(l if l.startswith('*') else re.sub(r'\b[A-Z][A-Z0-9]+\b',lambda m:names.get(m[0],m[0]),l) for l in instrumented.splitlines())+'\n'
        Path('preload-instrumented.f').write_text(q)
    q='\n'.join(l if l.startswith('*') else re.sub(r'\b[A-Z][A-Z0-9]+\b',lambda m:names.get(m[0],m[0]),l) for l in p.splitlines())+'\n'
    Path('preload-'+variant+'.f').write_text(q)
