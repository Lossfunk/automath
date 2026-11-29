import json
import re
from pathlib import Path
from sys import argv

root = Path(__file__).resolve().parent
data = json.loads((root / 'gap-eight-seeds.json').read_text())
for r in map(int, argv[1:]):
    row = data['seeds'][r]
    k, n = row['m'], row['n']
    supports, pivots = row['supports'], row['pivots']
    incidence = [[i for i,S in enumerate(supports) if v in S] for v in range(n)]
    neighbors = [sorted(set(u for i in incidence[v] for u in supports[i])) for v in range(n)]
    def fn(name, domain, codomain, vals, otherwise):
        return f'def {name} (v : Fin {domain}) : {codomain} :=\n  match v.val with\n' + ''.join(
            '  | '+str(i)+' => '+str(x)+'\n' for i,x in enumerate(vals)) + f'  | _ => {otherwise}\n'
    s = f'''import {'GapEightSeed'+str(r-1) if r else 'GapEightCubeBase'}

open Finset
namespace Unshardable.GapEight.Seed{r}
'''
    s += fn('supportList', k, f'List (Fin {n})', supports, '[]')
    s += f'def support (i : Fin {k}) : Finset (Fin {n}) := (supportList i).toFinset\n'
    s += f'def pivots : List (Fin {n}) := {pivots}\n'
    s += f'def pivot (i : Fin {k}) : Fin {n} := pivots.get ⟨i.val, i.isLt⟩\n' 
    s += fn('inc', n, f'List (Fin {k})', incidence, '[]')
    s += fn('adj', n, f'List (Fin {n})', neighbors, '[]')
    s += f'''
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem verify_all {{n : ℕ}} {{P : Fin n → Prop}} [DecidablePred P]
    (h : (List.finRange n).all (fun i => decide (P i)) = true) (i : Fin n) : P i :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem hSize (i : Fin {k}) : (support i).card ≤ 3 := by
  fin_cases i <;> decide

theorem hPivot (i : Fin {k}) : pivot i ∈ support i := by
  fin_cases i <;> decide

theorem hInj : Function.Injective pivot := by
  have hd : pivots.Nodup := by decide +kernel
  intro i j h
  exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hd) h))

theorem hFromInc (v : Fin {n}) :
    (inc v).all (fun i => decide (v ∈ supportList i)) = true := by
  fin_cases v <;> decide +kernel

theorem hFromSupport (i : Fin {k}) :
    (supportList i).all (fun v => decide (i ∈ inc v)) = true := by
  fin_cases i <;> decide +kernel

theorem hInc (v : Fin {n}) (i : Fin {k}) : i ∈ inc v ↔ v ∈ support i := by
  simp only [support,List.mem_toFinset]
  exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp (hFromInc v) i h),
    fun h => of_decide_eq_true (List.all_eq_true.mp (hFromSupport i) v h)⟩

theorem hAdjComplete (v : Fin {n}) :
    ((inc v).flatMap supportList).all (fun z => decide (z ∈ adj v)) = true := by
  fin_cases v <;> decide +kernel

theorem hAdj (v z : Fin {n}) (h : ∃ y ∈ inc v, y ∈ inc z) : z ∈ adj v := by
  obtain ⟨y,hy,hy'⟩ := h
  apply of_decide_eq_true (List.all_eq_true.mp (hAdjComplete v) z ?_)
  exact List.mem_flatMap.mpr ⟨y,hy,by simpa [support] using (hInc z y).mp hy'⟩

'''
    if r == 0:
        s += f'''theorem hSame (v : Fin 3 × Fin 31) :
    (cubeInc v).map (@finProdFinEquiv 3 30).toEmbedding =
      (inc (@finProdFinEquiv 3 31 v)).toFinset := by
  obtain ⟨g, j⟩ := v
  fin_cases g <;> fin_cases j <;> decide +kernel

theorem rawCover (E : Finset (Fin 93)) (h : E.card ≤ 4) :
    2 * E.card ≤ (E.biUnion (fun v => (inc v).toFinset)).card := by
  apply coverage_patch (@finProdFinEquiv 3 31).toEmbedding
    (@finProdFinEquiv 3 30).toEmbedding cubeInc inc adj ∅ 2 4
  · intro v _
    exact (@finProdFinEquiv 3 31).surjective v
  · intro v _
    exact hSame v
  · exact cube_cover
  · simp
  · exact hAdj
  · exact h

'''
    else:
        u,v,_i,_j,x = data['swaps'][r-1]
        s += f'''def marks : Finset (Fin {n}) := {{{u}, {v}, {x}}}

theorem hRoots (z : Fin {n}) (hz : z ∈ marks) : growCheck adj inc 2 (4-1) [z] = true := by
  simp only [marks,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> decide +kernel

theorem hSame (z : Fin {n-1}) : (Fin.castLEEmb (by decide : {n-1} ≤ {n}) z) ∉ marks →
    ((Seed{r-1}.inc z).toFinset).map (Fin.castLEEmb (by decide : {k-1} ≤ {k})) =
      (inc (Fin.castLEEmb (by decide : {n-1} ≤ {n}) z)).toFinset := by
  fin_cases z <;> decide +kernel

theorem rawCover (E : Finset (Fin {n})) (h : E.card ≤ 4) :
    2 * E.card ≤ (E.biUnion (fun v => (inc v).toFinset)).card := by
  apply coverage_patch (Fin.castLEEmb (by decide : {n-1} ≤ {n}))
    (Fin.castLEEmb (by decide : {k-1} ≤ {k})) (fun v => (Seed{r-1}.inc v).toFinset)
    inc adj marks 2 4
  · intro v hv
    have hSmall : v.val < {n-1} := by
      by_contra! hv'
      have H : v = ({x} : Fin {n}) := Fin.ext (by have := v.isLt; omega)
      exact hv (by simp [marks, H])
    exact ⟨⟨v.val,hSmall⟩,rfl⟩
  · exact hSame
  · exact Seed{r-1}.rawCover
  · exact hRoots
  · exact hAdj
  · exact h

'''
    s += f'''
theorem hCover (E : Finset (Fin {n})) (h : E.card ≤ 4) :
    2 * E.card ≤ (affected support E).card := by
  have hb := rawCover E h
  have he (v : Fin {n}) : (inc v).toFinset = incidence support v := by
    ext i
    simp [incidence, hInc]
  simpa only [he,affected] using hb

def layout : SizedLayout {k} ({k}+3) :=
  ⟨Fin {k},Fin {n},inferInstance,inferInstance,inferInstance,inferInstance,by simp,by simp,
    ⟨support,hSize,pivot,hInj,hPivot,hCover⟩⟩

#print axioms layout
end Unshardable.GapEight.Seed{r}
'''

    pattern = r'(?ms)^theorem (\w+) \((\w+) : Fin (\d+)\)\s*:\s*(.*?) := by\n  fin_cases \2 <;> decide(?: \+kernel)?$'
    def sub(m):
        name, v, n, ty = m.groups()
        return (f'theorem {name} ({v} : Fin {n}) : {ty} := by\n'
                f'  refine verify_all (P := fun {v} => {ty}) ?_ {v}\n'
                '  decide +kernel')
    s = re.sub(pattern, sub, s)
    (root/f'GapEightSeed{r}.lean').write_text(s)
