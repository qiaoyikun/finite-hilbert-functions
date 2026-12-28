import FiniteHilbert.FamilyDimensions
import FiniteHilbert.DualTopology
import FiniteHilbert.DualDimensions
import HilbertModality.PencilFourUpper
import HilbertModality.QuadraticBounds

/-!
# Equality of all quadratic modality thresholds under duality

The comparison takes place on each orbit-dimension stratum. It applies
equally to unions of families and to the empty set. The four-variable
case with two relations follows from the case with two outputs.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.SymSq

variable {n q r : ℕ} (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q+r = monomialCount n 2)

theorem dual_equiv_poly : Moduli.LocallyPolynomial (dualEquiv hn hq hr hs) :=
  dual_polynomial hn hr hs

theorem dual_equiv_inv_poly : Moduli.LocallyPolynomial (dualEquiv hn hq hr hs).symm :=
  dual_polynomial hn hq ((Nat.add_comm r q).trans hs)

theorem dual_presentation (a : Classes [1,n,q]) :
    Presentation.fiberDimension (dualEquiv hn hq hr hs a) = Presentation.fiberDimension a :=
  (dual_spec hn hr hs a).presentation

theorem dual_families (S : Set (Classes [1,n,q])) :
    Presentation.familyDimension (dualEquiv hn hq hr hs '' S) = Presentation.familyDimension S :=
  Moduli.family_dimension_eq _ (dual_equiv_poly hn hq hr hs) (dual_equiv_inv_poly hn hq hr hs)
    (dual_presentation hn hq hr hs) S

theorem dual_laws (S : Set (Classes [1,n,q])) :
    lawDim (Presentation.laws (dualEquiv hn hq hr hs '' S)) + natDim (q*(n+q)) =
      lawDim (Presentation.laws S) + natDim (r*(n+r)) := by
  have he (k : ℕ) : Presentation.offset [1,n,k] = k*(n+k) := by
    change (n+k-n)*(n+k) = _
    rw [Nat.add_sub_cancel_left]
  rw [← he,← he]
  exact (Moduli.law_family_shift _ (dual_equiv_poly hn hq hr hs)
    (dual_equiv_inv_poly hn hq hr hs) (dual_presentation hn hq hr hs) S).symm

include hn hq hr hs in
theorem dual_modality (k : ℕ) : ModalityAtLeast [1,n,q] k ↔ ModalityAtLeast [1,n,r] k :=
  Moduli.modality_iff _ (dual_equiv_poly hn hq hr hs) (dual_equiv_inv_poly hn hq hr hs)
    (dual_presentation hn hq hr hs) k

include hn hq hr hs in
theorem dual_exactly (k : ℕ) : ModalityExactly [1,n,q] k ↔ ModalityExactly [1,n,r] k :=
  and_congr (dual_modality hn hq hr hs _) (not_congr (dual_modality hn hq hr hs _))

theorem two_relations_four : ModalityExactly [1,4,8] 1 :=
  (dual_exactly (n := 4) (q := 2) (r := 8) (by decide) (by decide) (by decide)
    (by decide) 1).mp ⟨pencil_lower (by decide),Pencil4.upper⟩

end FiniteHilbert.SymSq
