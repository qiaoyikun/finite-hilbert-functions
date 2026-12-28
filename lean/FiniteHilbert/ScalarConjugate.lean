import FiniteHilbert.ScalarTable
import FiniteHilbert.ConjugateLaw

/-!
# Coefficientwise conjugation for every scalar-tail multiplication table
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.ScalarTail

variable {e d m : ℕ} (σ : ℂ ≃+* ℂ) {B : Frame e d m}
  (hf : ∀ i, twist σ _ (B i) = B i)

include hf

theorem twist_W (c : Coeff) (p q : ℕ) :
    twist σ _ (W B c p q) = W B (σ ∘ c) p q := by
  have hp (n) : twist σ _ (P B n) = P B n := by
    unfold P
    split
    · exact hf _
    exact map_zero _
  unfold W
  split_ifs
  · exact hf _
  · rw [LinearEquiv.map_smulₛₗ,hp]
    rfl
  · exact map_zero _
  exact hp _

theorem conjugate_scalar (c : Coeff) :
    conjugate σ (law B c) = law B (σ ∘ c) := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  have ht := conjugate_mul σ (law B c) (B i) (B j)
  rw [hf,hf,law_basis,twist_W σ hf] at ht
  exact ht.trans (law_basis _ _ _ _).symm

end FiniteHilbert.ScalarTail
