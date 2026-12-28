import FiniteHilbert.ScalarIsomorphisms
import FiniteHilbert.ScalarSmallCells

/-!
# The factors of the order isomorphism space

Composition acts separately on positive powers and on each exact cell.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}


abbrev Choices (n : ℕ) := {p // Allowed n p}

abbrev Fibres (k K : Subfield ℂ) := ∀ J, ↥(cell he k J) ≃ ↥(cell hf K J)

def factors (k K : Subfield ℂ) :
    (vertices k n e ≃o vertices K n f) ≃ Choices n × Fibres he hf k K :=
  (allIsos he hf k K).trans (Equiv.sigmaEquivProdOfEquiv fun p ↦
    Equiv.piCongrRight fun J ↦ Equiv.equivCongr (Equiv.refl _)
      (Equiv.setCongr (fixed_cell hf p.property K J)))

variable (q : vertices k n e ≃o vertices K n f)

theorem factors_label (hi : Valid n i) :
    q (power he k i) = power hf K ((factors he hf k K q).1.val i) :=
  map_power he hf q hi

theorem factors_cell (a : ↥(cell he k J)) :
    ((factors he hf k K q).2 J a).val = q a.val := rfl

theorem preserves_cell : q x ∈ cell hf K J ↔ x ∈ cell he k J := by
  rw [← fixed_cell hf (restrict he hf q) K J,image_iff he hf q]

variable {g : ℕ} (hg : n+2 < g) {L : Subfield ℂ} (u : vertices K n f ≃o vertices L n g)

theorem factors_comp_label :
    (factors he hg k L (q.trans u)).1.val =
      (factors he hf k K q).1.val.trans (factors hf hg K L u).1.val := by
  change action he hg (q.trans u) = (action he hf q).trans (action hf hg u)
  ext i
  rw [Equiv.trans_apply]
  by_cases hi : Valid n i
  · apply (power_eq hg L (index_valid he hg (q.trans u) hi)
      (index_valid hf hg u (index_valid he hf q hi))).mp
    rw [← map_index he hg (q.trans u) hi,← map_index hf hg u (index_valid he hf q hi),
      ← map_index he hf q hi,OrderIso.trans_apply]
  rw [(restrict he hg (q.trans u)).outside hi,(restrict he hf q).outside hi,
    (restrict hf hg u).outside hi]

theorem factors_comp_cell (J : Finset ℕ) :
    (factors he hg k L (q.trans u)).2 J =
      ((factors he hf k K q).2 J).trans ((factors hf hg K L u).2 J) := by
  apply Equiv.ext
  intro a
  exact Subtype.ext rfl

end FiniteHilbert.LongScalar.Exact
