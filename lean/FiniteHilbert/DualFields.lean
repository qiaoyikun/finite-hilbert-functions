import FiniteHilbert.ConjugateDual
import FiniteHilbert.CompareByFields
import HilbertModality.PencilFourUpper
import HilbertModality.QuadraticBounds

/-!
# Quadratic duality preserves the field of definition and the parameter count

The resulting proof of equality of modalities is independent of
the comparison by charts and of the dimensions of stabilizers.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.SymSq

variable {n q r : ℕ} (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
  (hs : q+r = monomialCount n 2)

section
variable (k : Subfield ℂ)

theorem dual_moduliField (a : Classes [1,n,q]) :
    moduliField k (dualEquiv hn hq hr hs a) = moduliField k a :=
  moduliField_of_injective (dualEquiv hn hq hr hs).injective
    (fun σ _ ↦ dual_twist σ hn hr hs) a

theorem dual_field (a : Classes [1,n,q]) :
    classField k (dualEquiv hn hq hr hs a) = classField k a :=
  by rw [classField_moduliField,classField_moduliField,dual_moduliField]

theorem dual_count (a : Classes [1,n,q]) :
    count k (dualEquiv hn hq hr hs a) = count k a :=
  count_eq_of_field (dual_field hn hq hr hs k a)

def dualLevel (i : ℕ) :
    {a : Classes [1,n,q] // count k a = i} ≃ {b : Classes [1,n,r] // count k b = i} :=
  Equiv.subtypeEquiv (dualEquiv hn hq hr hs)
    (fun a ↦ by rw [dual_count])

end

include hn hq hr hs in
theorem dual_modality_by_fields (m : ℕ) :
    ModalityAtLeast [1,n,q] m ↔ ModalityAtLeast [1,n,r] m := by
  let k := (algebraMap ℚ ℂ).fieldRange
  letI : Countable k := (Set.countable_range (algebraMap ℚ ℂ)).to_subtype
  exact equivariant_modality (k := k) (dualEquiv hn hq hr hs)
    (fun σ _ ↦ dual_twist σ hn hr hs) m

include hn hq hr hs in
theorem dual_exactly_by_fields (m : ℕ) :
    ModalityExactly [1,n,q] m ↔ ModalityExactly [1,n,r] m :=
  and_congr (dual_modality_by_fields hn hq hr hs _)
    (not_congr (dual_modality_by_fields hn hq hr hs _))

theorem two_relations_by_fields : ModalityExactly [1,4,8] 1 :=
  (dual_exactly_by_fields (n := 4) (q := 2) (r := 8) (by decide) (by decide) (by decide)
    (by decide) 1).mp ⟨pencil_lower (by decide),Pencil4.upper⟩

end FiniteHilbert.SymSq
