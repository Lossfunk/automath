"""Generate only assertions to check; the Lean kernel verifies their terms."""
from pathlib import Path
N=972;D=528; K=64
opts='set_option maxRecDepth 40000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2048'
def write(name,imps,body):
    Path(name+'.lean').write_text('\n'.join(f'import {i}' for i in imps)
       +f'\nnamespace StanleyGraph\n{opts}\n'+body+'\nend StanleyGraph\n')
def strength(lemma,p,n,base):
    starts=list(range(0,n,K))
    text=''
    for l in starts:
        text+=f"private theorem {base}_{l} : (List.range' {l} {min(K,n-l)}).all ({p})=true := by rfl\n"
    text+=f'theorem {lemma} : ∀ i<{n}, ({p}) i=true := by\n  intro i hi\n'
    for l in starts[:-1]:
        text+=f'  by_cases h{l} : i<{l+K}\n  · exact chunk_sound {base}_{l} (by omega) (by omega)\n'
    return text+f'  exact chunk_sound {base}_{starts[-1]} (by omega) (by omega)\n'
for k in range(17):
    write(f'PathCheck{k}',[f'DataRow{k}'],strength(f'checkedPath{k}',f'pathOk row{k}',N,f'pc{k}')+f'''
theorem checkedBalls{k} : ∀ b≤5, getB row{k} b=ball row{k} b := by
  intro b hb
  interval_cases b <;> rfl
''')
write('TreesCheck',['BandPaths'],strength('checkedTrees','fun i => checkTree (dm i) (treeAt i)',D,'tc'))
body='def rowAt : Nat → Row\n'+''.join(f'  | {k} => row{k}\n' for k in range(17))+'  | _ => row0\n'
write('RowSet',[f'DataRow{k}' for k in range(17)],body)
write('CoverCheck',['RowSet'],strength('checkedCover','fun i => cover rowAt i == full',N,'cc'))
body=''
for typ in ('Paths','Balls'):
    target='∀ i<limit, pathOk (rowAt k) i=true' if typ=='Paths' else '∀ b≤5, getB (rowAt k) b=ball (rowAt k) b'
    body+=f'theorem proved{typ} : ∀ k<17, {target} := by\n  intro k hk\n  interval_cases k\n'
    body+=''.join(f'  · exact checked{typ.removesuffix("s") if typ=="Paths" else typ}{k}\n' for k in range(17))
write('Main',['Lower','TreesCheck','CoverCheck']+[f'PathCheck{k}' for k in range(17)],body+'''
theorem chain_upper {A B : Set Band} (hA : anti A) (hB : anti B) :
    ∃ n≤5, Walk chainEdge n A B :=
  exact_cover_sound rowAt provedPaths checkedTrees provedBalls
    (fun i hi => beq_iff_eq.mp (checkedCover i hi)) hA hB

/-- A connected 17-element poset separating the diameters by at least two. -/
theorem counterexample17 :
    Fintype.card Band=17 ∧ connected Set.univ ∧
      (∃ I J : Set Band, ideal I ∧ ideal J ∧
        ∀ n, Walk orderEdge n I J → 7≤n) ∧
      (∀ A B : Set Band, anti A → anti B → ∃ n≤5, Walk chainEdge n A B) :=
  ⟨band_card,band_connected,⟨setOf oddLow,setOf evenLow,odd_ideal,even_ideal,
     fun _ => order_lower⟩,fun _ _ => chain_upper⟩

#print axioms counterexample17
''')
