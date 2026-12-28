import FiniteHilbert.OperatorMinors
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Degree and leading coefficient of a minor with arbitrary input vectors and covectors. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

def leadingMatrix (v : Fin k → Fin n → K) (l : Fin k → Dual K (Fin n → K)) :=
  Matrix.of fun i b ↦ l b (v i)

theorem operator_matrix (T : Op K n) (v : Fin k → Fin n → K)
    (l : Fin k → Dual K (Fin n → K)) :
    operatorMinor T v l =
      ((X : K[X]) • (leadingMatrix v l).map C +
        (leadingMatrix (fun i ↦ -T (v i)) l).map C).det := by
  unfold operatorMinor
  congr 1
  ext i b
  simp [leadingMatrix,relation,extend_lift,sub_eq_add_neg]

theorem operator_degree (T : Op K n) (v : Fin k → Fin n → K)
    (l : Fin k → Dual K (Fin n → K)) : (operatorMinor T v l).natDegree ≤ k := by
  rw [operator_matrix]
  simpa using natDegree_det_X_add_C_le (leadingMatrix v l)
    (leadingMatrix (fun i ↦ -T (v i)) l)

theorem operator_coeff (T : Op K n) (v : Fin k → Fin n → K)
    (l : Fin k → Dual K (Fin n → K)) :
    (operatorMinor T v l).coeff k = (leadingMatrix v l).det := by
  rw [operator_matrix]
  simpa using coeff_det_X_add_C_card (leadingMatrix v l)
    (leadingMatrix (fun i ↦ -T (v i)) l)

end FiniteHilbert.PencilIndex
