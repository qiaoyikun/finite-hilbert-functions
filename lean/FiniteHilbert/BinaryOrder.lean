import FiniteHilbert.BinaryLimit
import FiniteHilbert.BinarySplit

/-!
# The complete specialization test for binary forms

The left side uses the unmarked algebra order. The right side only
uses projective equivalence, multiplicities and permutations.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {u v : Vec (deg L)}

theorem algebra_le : algebra h v ≤ algebra h u ↔
    algebra h u = algebra h v ∨ Constant v ∨
      ∃ σ : Equiv.Perm (Fin (deg L)), SplitAt u (v ∘ σ) := by
  refine ⟨necessary h,?_⟩
  rintro (he|hc|⟨σ,hσ⟩)
  · exact he.ge
  · exact contract h hc
  rw [← algebra_perm h v σ]
  exact contract_split h hσ

theorem algebra_le_roots : algebra h v ≤ algebra h u ↔
    ∃ σ : Equiv.Perm (Fin (deg L)), Limit (images u) (v ∘ σ) := by
  refine ⟨limit_roots h,?_⟩
  rintro ⟨σ,hσ⟩
  rw [← algebra_perm h v σ]
  rcases ordered_limit hσ with he|hc|hs
  · exact (same_of_images h he).ge
  · exact contract h hc
  exact contract_split h hs

theorem algebra_le_coefficients : algebra h v ≤ algebra h u ↔
    Limit (elementary '' images u) (elementary v) :=
  ⟨limit_coefficients h,fun hl ↦ (algebra_le_roots h).mpr (order_lift hl)⟩

end FiniteHilbert.BinaryForms
