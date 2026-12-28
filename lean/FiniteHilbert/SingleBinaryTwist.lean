import FiniteHilbert.SingleBinary
import FiniteHilbert.ConjugateLaw

/-!
# Field automorphisms of a monic binary presentation
-/

noncomputable section
open HilbertModality FiniteHilbert.ScalarTail FiniteHilbert.Parameters
namespace FiniteHilbert.SingleBinary

variable {d m : ℕ} (σ : ℂ ≃+* ℂ) {B : Base d m}
    (hf : ∀ i, twist σ _ (B i) = B i)

include hf

theorem twist_word (r : Vec m) (p q : ℕ) :
    twist σ _ (word B r p q) = word B (twist σ _ r) p q := by
  unfold word P
  split_ifs <;> first | exact hf _ | exact map_zero _ | rfl

theorem conjugate_product (r : Vec m) :
    conjugate σ (product B r) = product B (twist σ _ r) := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  have ht := conjugate_mul σ (product B r) (B i) (B j)
  rw [hf,hf,product_basis,twist_word σ hf] at ht
  exact ht.trans (product_basis _ _ _ _).symm

end FiniteHilbert.SingleBinary
