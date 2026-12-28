import FiniteHilbert.OperatorRowSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Recognize a row frame by a leading coefficient. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

theorem standard_frame (K : Type*) [Field K] (hk : k ≤ n) :
    ∃ v : Fin k → Fin n → K, ∃ d, DualFrame v d := by
  classical
  refine ⟨fun i ↦ Pi.single (Fin.castLE hk i) 1,fun b ↦ LinearMap.proj (Fin.castLE hk b),?_⟩
  intro i b
  simp [Pi.single_apply,(Fin.castLE_injective hk).eq_iff,eq_comm]

theorem frame_iff (T : Op K n) (v : Fin k → Fin n → K) :
    (∃ d, DualFrame v d) ↔ ∃ l, (operatorMinor T v l).coeff k ≠ 0 := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,by rw [hd.top]; exact one_ne_zero⟩
  rintro ⟨l,hl⟩
  rw [operator_coeff] at hl
  let M := leadingMatrix v l
  refine ⟨fun b ↦ ∑ j, M⁻¹ j b • l j,fun i b ↦ ?_⟩
  have he := congrArg (fun N : Matrix (Fin k) (Fin k) K ↦ N i b)
    (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hl))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  simpa only [M,Matrix.mul_apply,leadingMatrix,Matrix.of_apply,Matrix.one_apply,mul_comm] using he

end FiniteHilbert.PencilIndex
