import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Defs

/-! Two output coordinates, in the same order as the two rows of a matrix. -/
noncomputable section
open Module Matrix
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}

abbrev Rows (K : Type*) := Fin 2 → K

def first : Dual K (Rows K) := LinearMap.proj 0
def second : Dual K (Rows K) := LinearMap.proj 1

def Coeff (w : Rows K ≃ₗ[K] Rows K) (a b c d : K) : Prop :=
  (∀ z, w z 0 = a*z 0 + b*z 1) ∧ (∀ z, w z 1 = c*z 0 + d*z 1)

theorem coefficients (w : Rows K ≃ₗ[K] Rows K) :
    ∃ a b c d : K, a*d-b*c ≠ 0 ∧ Coeff w a b c d := by
  let M := LinearMap.toMatrix' w.toLinearMap
  refine ⟨M 0 0,M 0 1,M 1 0,M 1 1,?_,?_⟩
  · rw [← det_fin_two]
    unfold M
    rw [LinearMap.det_toMatrix']
    exact w.isUnit_det'.ne_zero
  have ha (z : Rows K) (i : Fin 2) :
      w z i = M i 0 * z 0 + M i 1 * z 1 := by
    have he : w z = M *ᵥ z := by
      unfold M
      rw [← toLin'_apply,toLin'_toMatrix']
      rfl
    rw [he,mulVec,dotProduct,Fin.sum_univ_two]
  exact ⟨fun z ↦ ha z 0,fun z ↦ ha z 1⟩

theorem from_coeff (h : a*d-b*c ≠ 0) : ∃ w : Rows K ≃ₗ[K] Rows K, Coeff w a b c d := by
  let M : Matrix (Fin 2) (Fin 2) K := !![a,b;c,d]
  have hu : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
    rw [det_fin_two]
    exact h))
  obtain ⟨i⟩ := hu.nonempty_invertible
  let w := M.toLinearEquiv' i
  have he (z : Rows K) : w z = M *ᵥ z := by
    change w.toLinearMap z = _
    rw [show w.toLinearMap = _ from toLinearEquiv'_apply M i,toLin'_apply]
  refine ⟨w,fun z ↦ ?_,fun z ↦ ?_⟩ <;>
    rw [he,mulVec,dotProduct,Fin.sum_univ_two] <;> rfl

end FiniteHilbert.RegularPencil
