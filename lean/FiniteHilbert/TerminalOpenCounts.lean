import FiniteHilbert.LocalTopCounts
import FiniteHilbert.TerminalGeneric
import FiniteHilbert.MaximalModels

/-!
# Arithmetic of nonempty opens of a terminal diagram

The parameter counts refer to the largest orbits in the open.
Forms are counted by complex isomorphism class. A count of zero
does not itself guarantee a form over the field.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r m : ℕ} (h : Shape H r) (k : Subfield ℂ) {U : Set (Classes H)}
    (hu : IsOpen U) (hn : U.Nonempty)

include h

theorem dense_conjugates (a : Classes H) :
    Dense (classOrbit k a) ↔ fiberDimension a = min (r * lastSize H) (embDim H ^ 2 - 1) ∧
      count k a = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_top h.irreducible_classes h.total_dimension,h.generic_gap,h.top_iff]

include hu hn

theorem open_counts (m : ℕ) :
    (∃ a ∈ topLevel H ∩ U, count k a = m) ↔
      m ≤ r * lastSize H + 1 - embDim H ^ 2 ∧ Available k m := by
  rw [local_parameters h.irreducible_classes h.total_dimension k hu hn,h.generic_gap]

theorem open_positive (hm : 0 < m) :
    Nonempty (↥{a ∈ topLevel H ∩ U | count k a = m} ≃ ℂ) ↔
      m ≤ r * lastSize H + 1 - embDim H ^ 2 ∧ Available k m := by
  rw [local_positive h.irreducible_classes h.total_dimension k hu hn hm,h.generic_gap]

theorem open_algebraic (hp : embDim H ^ 2 ≤ r * lastSize H) :
    Nonempty (↥{a ∈ topLevel H ∩ U | count k a = 0} ≃ k) :=
  local_zero h.irreducible_classes h.total_dimension k hu hn (by have := h.generic_gap; omega)

theorem open_many (hm : m < r * lastSize H + 1 - embDim H ^ 2) (ha : Available k m) :
    Nonempty (familyOrbits k (topLevel H ∩ U) m ≃ k) :=
  local_below h.irreducible_classes h.total_dimension k hu hn (by rwa [h.generic_gap]) ha

theorem open_generic (ha : Available k (r * lastSize H + 1 - embDim H ^ 2)) :
    ∃ a ∈ topLevel H ∩ U, Dense (classOrbit k a) ∧
      familyOrbits k (topLevel H ∩ U) (r * lastSize H + 1 - embDim H ^ 2) =
        {classOrbit k a} := by
  rw [← h.generic_gap] at ha ⊢
  exact local_last h.irreducible_classes h.total_dimension k hu hn ha

theorem open_models (hp : embDim H ^ 2 ≤ r * lastSize H) :
    Nonempty (↥{a ∈ topLevel H ∩ U | HasForm k a} ≃ k) ∧
    Nonempty (↥{a ∈ topLevel H ∩ U | HasForm ℤ a} ≃ ℕ) := by
  have hi := not_finite_iff_infinite.mp (mt h.finite_iff.mp hp.not_gt)
  have ho := (topLevel_open H).inter hu
  have he := meets_top h.irreducible_classes hu hn
  exact ⟨h.open_forms k hi ho he,h.integral_card hi (by rwa [ho.interior_eq])⟩

end FiniteHilbert.Terminal.Shape
