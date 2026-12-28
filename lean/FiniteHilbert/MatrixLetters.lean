import FiniteHilbert.FlagCost
import FiniteHilbert.SolutionParameters

/-!
# A matrix and its induced map on the letters

The i-th row of T records the coefficients of the image of X_i.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {n : ℕ}

def letters (T : Square n) : Module.End ℂ (Vec n) := (Pi.basisFun ℂ (Fin n)).constr ℂ T

theorem letters_basis (T : Square n) (i : Fin n) : letters T (basisVector i) = T i := by
  rw [show basisVector i = (Pi.basisFun ℂ _) i by rw [Pi.basisFun_apply]; rfl,
    letters,Basis.constr_basis]

theorem letters_apply (T : Square n) (x : Vec n) : letters T x = ∑ i, x i • T i := by
  conv_lhs => rw [← sum_basis x]
  simp only [map_sum,map_smul,letters_basis]

theorem scalar_iff (T : Square n) : Scalar T ↔ ∃ t : ℂ, letters T = t • 1 := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,LinearMap.ext fun x ↦ ?_⟩
    rw [letters_apply,LinearMap.smul_apply,Module.End.one_apply]
    conv_rhs => rw [← sum_basis x]
    simp only [h,Finset.smul_sum,smul_comm t (x _)]
  rintro ⟨t,h⟩
  exact ⟨t,fun i ↦ by rw [← letters_basis T i,h,LinearMap.smul_apply,Module.End.one_apply]⟩

def vectorTransport (n : ℕ) : Transport (Vec n) (Fin n) where
  read := LinearMap.id
  injective := Function.injective_id
  act σ v := σ ∘ v
  coord _ _ _ := rfl

theorem plane_entries (W : Submodule ℂ (Vec n)) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ finrank ℂ W * (n - finrank ℂ W) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ v ∈ W, σ ∘ v ∈ W := by
  obtain ⟨Z,hz,hc,hf⟩ := (vectorTransport n).flag_cost (W := W) bot_le le_top
  rw [finrank_bot,Nat.sub_zero,finrank_top,Module.finrank_pi,Fintype.card_fin] at hc
  refine ⟨Z,hz,hc,fun σ hσ ↦ hf σ ?_ (fun _ _ ↦ trivial) hσ⟩
  intro v hv
  rw [Submodule.mem_bot] at hv
  rw [hv,Submodule.mem_bot]
  exact funext fun i ↦ map_zero σ

end FiniteHilbert.Terminal.Flow
