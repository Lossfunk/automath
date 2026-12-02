import ScalarProgramme
import CertificateCore

namespace Coverage
def sampleMinor {R : Type*} [Semiring R] (P : Program k) (f : Form k) (D : ℕ)
    (x : Fin k → R) (indices : Fin (D+1) → Fin k) : Matrix (Fin (D+1)) (Fin (D+1)) R :=
  fun i j => (scRun (dualOps R) (fun u => (x u,oneAt (indices j) u))
    ((i.val:R),0) P f).2

theorem cast_sampleMinor {R S : Type*} [CommSemiring R] [CommSemiring S] (r : R→+*S)
    (P : Program k) (f : Form k) (D : ℕ) (x : Fin k → R) (indices : Fin (D+1) → Fin k) :
    (sampleMinor P f D x indices).map r = sampleMinor P f D (fun i => r (x i)) indices := by
  ext i j
  unfold sampleMinor
  rw [Matrix.map_apply]
  have hr := scRun_rel (castDual_rel r)
    (θ := fun u => (x u,oneAt (indices j) u))
    (φ := fun u => (r (x u),oneAt (indices j) u))
    (fun i => by simp [map_oneAt])
    (t := (i.val,0)) (u := (i.val,0)) (by simp) P f
  exact congrArg Prod.snd hr
end Coverage
