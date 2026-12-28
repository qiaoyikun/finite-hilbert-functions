import FiniteHilbert.UnifiedQuadrics
import FiniteHilbert.QuadraticCases
import FiniteHilbert.HigherFormula

/-!
# The terminal formula with a uniform proof for quadratic pencils

The estimates with positive modality are independent of the earlier
four-generator case split and of the companion upper bounds.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem uniform_saving (hp : embDim H ^ 2 ≤ r * lastSize H) : Saving H r 0 := by
  rcases h.degree.eq_or_lt with hd|hd
  · have hs := h.slots
    rw [← hd] at hs
    rcases Quadrics.at_square h.letters_pos hs hp with he|he
    · exact h.ternary_saving hd.symm he.1 he.2.1 he.2.2
    exact h.plane_saving hd.symm (by omega) (by omega) (by omega)
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_saving ht hj

theorem uniform_positive (hp : embDim H ^ 2 ≤ r * lastSize H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.saving_exact (h.uniform_saving hp) (by decide)

theorem uniform_formula :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases lt_or_ge (r * lastSize H) (embDim H ^ 2) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp]
    exact h.zero_iff.mpr hp
  exact h.uniform_positive hp

theorem uniform_boundary (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_boundary (h.uniform_saving hp) k hx

theorem uniform_dense (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_dense (h.uniform_saving hp) k x

end FiniteHilbert.Terminal.Shape
