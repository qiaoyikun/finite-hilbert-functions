import FiniteHilbert.OperatorRowSpace

/-! Factor every minor when the span of the chosen rows is invariant. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin k → Fin n → K} {d : Fin k → Cov K n}

def StableRows (T : Op K n) (v : Fin k → Fin n → K) : Prop :=
  ∀ a : Cov K n, (∀ i, a (v i) = 0) → ∀ i, a (T (v i)) = 0

theorem StableRows.interpolate (h : StableRows T v) (hd : DualFrame v d)
    (l : Cov K n) (i : Fin k) :
    l (T (v i)) = ∑ b, d b (T (v i)) * l (v b) := by
  let a := l - ∑ b, l (v b) • d b
  have ha : ∀ j, a (v j) = 0 := by
    intro j
    simp [a,LinearMap.sum_apply,hd j]
  simpa [a,LinearMap.sum_apply,sub_eq_zero,mul_comm] using h a ha i

theorem StableRows.factor (h : StableRows T v) (hd : DualFrame v d)
    (l : Fin k → Cov K n) :
    operatorMinor T v l = operatorMinor T v d * C (leadingMatrix v l).det := by
  unfold operatorMinor
  rw [RingHom.map_det,← Matrix.det_mul]
  congr 1
  ext i b
  simp only [Matrix.mul_apply,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
    leadingMatrix,relation,map_sub,map_smul,extend_lift,smul_eq_mul]
  rw [h.interpolate hd (l b) i]
  simp [sub_mul,Finset.sum_sub_distrib,hd i,mul_assoc]

end FiniteHilbert.PencilIndex
