import FiniteHilbert.DimensionShifts
import FiniteHilbert.TerminalModality

/-!
# Explicit dimension shifts for duality at the last graded piece

All statements use the same Paired hypothesis as the order and
modality comparisons. No finiteness of the class space is assumed.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

include h

theorem radical_sum :
    radicalDim H + lastSize K = radicalDim K + lastSize H := by
  have ht := same_ranks h.letters h.degree 1
  rw [h.left.ranks 1 le_rfl (by have := h.left.degree; omega),
      h.right.ranks 1 le_rfl (by have := h.right.degree; omega)] at ht
  simpa only [radicalDim,List.drop_one] using ht

theorem radical_le (hle : lastSize H ≤ lastSize K) : radicalDim H ≤ radicalDim K := by
  have := h.radical_sum
  omega

theorem radical_sub : radicalDim K-radicalDim H = lastSize K-lastSize H := by
  have := h.radical_sum
  omega

theorem comparisons (hle : lastSize H ≤ lastSize K) {a : Classes H} {b : Classes K}
    (he : fiberDimension b = fiberDimension a) :
    derivations b = derivations a + embDim H * (lastSize K-lastSize H) ∧
    orbitDimension b = orbitDimension a + (lastSize K-lastSize H) *
      (radicalDim H+radicalDim K-embDim H) := by
  rw [← h.radical_sub]
  exact shifts h.letters (h.radical_le hle) he

theorem dual_shifts (hle : lastSize H ≤ lastSize K) (a : Classes H) :
    derivations (h.dual a) = derivations a + embDim H * (lastSize K-lastSize H) ∧
    orbitDimension (h.dual a) = orbitDimension a + (lastSize K-lastSize H) *
      (radicalDim H+radicalDim K-embDim H) :=
  h.comparisons hle (h.fiber_eq a)

theorem family_shifts (hle : lastSize H ≤ lastSize K) (S : Set (Classes H)) :
    lawDim (laws (h.dual '' S)) = lawDim (laws S) +
      natDim ((lastSize K-lastSize H)*(radicalDim H+radicalDim K-embDim H)) := by
  rw [← h.radical_sub]
  exact family_gap h.letters (h.radical_le hle) (h.family_eq S)

end FiniteHilbert.Terminal.Paired
