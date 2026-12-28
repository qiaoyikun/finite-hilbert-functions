import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Divisibility from a cofactor expansion after a row replacement. -/
namespace FiniteHilbert.PencilIndex

theorem replaced_row {R : Type*} [CommRing R] {k : ℕ}
    (D : Matrix (Fin (k+1)) (Fin (k+1)) R) (c : Fin (k+1) → R) (i : Fin (k+1))
    (p : R) (he : ∀ b, p ∣ ∑ j, c j * D j b)
    (hm : ∀ b : Fin (k+1), p ∣ (D.submatrix i.succAbove b.succAbove).det) :
    p * p ∣ c i * D.det := by
  rw [← smul_eq_mul (c i),← Matrix.det_updateRow_sum,Matrix.det_succ_row _ i]
  apply Finset.dvd_sum
  intro b _
  rw [Matrix.updateRow_self,Matrix.submatrix_updateRow_succAbove]
  refine mul_dvd_mul (dvd_mul_of_dvd_right ?_ _) (hm b)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he b

end FiniteHilbert.PencilIndex
