import FiniteHilbert.TerminalIrreducible
import FiniteHilbert.TerminalDeficit
import FiniteHilbert.NonmaximalCounts

/-!
# A class bound away from the full projective orbit dimension
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

def Saving (H : HF) (r b : ℕ) : Prop := ∀ (k : Subfield ℂ) (x : Classes H),
  fiberDimension x < embDim H ^ 2 - 1 →
    count k x + embDim H ^ 2 ≤ r * lastSize H + b

variable {b : ℕ}
include h

theorem below_projective {x : Classes H} (hx : x ∉ topLevel H) :
    fiberDimension x < embDim H ^ 2 - 1 :=
  (lt_of_le_of_ne (le_maxFiber x) hx).trans_le
    (h.maximum_le.trans (min_le_right _ _))

theorem saving_upper (hs : Saving H r b) (hb : b ≤ 1) (k : Subfield ℂ) (x : Classes H) :
    count k x + embDim H ^ 2 ≤ r * lastSize H + 1 := by
  rcases lt_or_ge (fiberDimension x) (embDim H ^ 2 - 1) with hx|hx
  · exact (hs k x hx).trans (by omega)
  have := count_plus_fiber h.total_dimension k x
  omega

theorem saving_exact (hs : Saving H r b) (hb : b ≤ 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  letI := prime_countable
  refine ⟨h.deficit,(atMost_iff ⊥ _ _).mpr fun x ↦ (count_le_iff _ _).mp ?_⟩
  have := h.saving_upper hs hb ⊥ x
  omega

theorem saving_boundary (hs : Saving H r 0) (k : Subfield ℂ) {x : Classes H}
    (hx : x ∉ topLevel H) : count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have := hs k x (h.below_projective hx)
  omega

theorem saving_dense (hs : Saving H r 0) (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_count h.irreducible_classes h.total_dimension]
  have hn : 0 < embDim H ^ 2 := pow_pos h.letters_pos _
  have hm := h.projective_bound x
  have hl := h.saving_upper hs (by decide) k x
  rcases lt_or_ge (fiberDimension x) (embDim H ^ 2 - 1) with hx|hx
  · have := hs k x hx
    omega
  have := count_plus_fiber h.total_dimension k x
  omega

end FiniteHilbert.Terminal.Shape
