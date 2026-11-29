from pathlib import Path
from sys import argv
for n in map(int,argv[1:]):
    s=f'''import GapEightArcSplit
namespace Unshardable.GapEightFour
namespace Arc{n}
set_option maxHeartbeats 0
set_option maxRecDepth 50000
'''
    s+=f'theorem suffix{n} : suffixCheck ([] : List (Fin {n})) = true := by decide\n'
    for j in range(n-1,0,-1):
        L=str(list(range(j+1,n)))
        s+=f'theorem front{j} : frontCheck ({j} : Fin {n}) {L} = true := by decide +kernel\n'
        R=str(list(range(j,n)))
        s+=f'theorem suffix{j} : suffixCheck ({R} : List (Fin {n})) = true := suffix_cons suffix{j+1} front{j}\n'
    s+= f'''end Arc{n}
theorem arc{n} : anchorCheck {n} = true := by
  exact Arc{n}.suffix1
#print axioms arc{n}
end Unshardable.GapEightFour
'''
    Path(f'GapEightArc{n}.lean').write_text(s)
