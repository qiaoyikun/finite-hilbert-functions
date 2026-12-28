import FiniteHilbert.OperatorRowSpace

/-! One extra column evaluated against the signed minors of a rectangular array. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

def signedMinor (T : Op K n) (u : Fin (k+1) → Fin n → K) (l : Fin k → Cov K n)
    (i : Fin (k+1)) : K[X] :=
  (-1)^i.val * operatorMinor T (u ∘ i.succAbove) l

theorem signed_zero (T : Op K n) (u : Fin (k+1) → Fin n → K) (l : Fin k → Cov K n) :
    signedMinor T u l 0 = operatorMinor T (u ∘ Fin.succ) l := by
  simp [signedMinor,Fin.succAbove_zero]

theorem bordered (T : Op K n) (u : Fin (k+1) → Fin n → K) (l : Fin k → Cov K n)
    (a : Cov K n) :
    (∑ i, signedMinor T u l i * extend a (relation T (u i))) =
      operatorMinor T u (Fin.cons a l) := by
  rw [operatorMinor,Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [signedMinor,mul_right_comm,Matrix.of_apply,Fin.cons_zero]
  congr 1

end FiniteHilbert.PencilIndex
