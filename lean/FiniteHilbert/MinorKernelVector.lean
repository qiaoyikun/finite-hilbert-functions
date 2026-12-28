import FiniteHilbert.OperatorEvaluation
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A spare kernel vector annihilated by the current covectors. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {k : ℕ} {T : Op K n}

theorem extra_vector (h : k < finrank K (ker T))
    (l : Fin k → Dual K (Fin n → K)) :
    ∃ (u : Fin n → K) (a : Dual K (Fin n → K)), T u = 0 ∧ a u = 1 ∧ ∀ i, l i u = 0 := by
  let F : ker T →ₗ[K] (Fin k → K) := (LinearMap.pi l).comp (ker T).subtype
  have hn : ¬ Function.Injective F := by
    intro hf
    apply h.not_ge
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  rw [injective_iff_map_eq_zero] at hn
  push_neg at hn
  obtain ⟨x,hx,ne⟩ := hn
  obtain ⟨i,hi⟩ : ∃ i, (x : Fin n → K) i ≠ 0 := by
    by_contra! ha
    exact ne (Subtype.ext (funext ha))
  exact ⟨x,(x.val i)⁻¹ • LinearMap.proj i,x.property,inv_mul_cancel₀ hi,
    fun i ↦ congrFun hx i⟩

end FiniteHilbert.PencilIndex
