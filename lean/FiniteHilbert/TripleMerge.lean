import FiniteHilbert.TripleFrames
import FiniteHilbert.ChainLabels

/-! Three collisions leaving the fourth coordinate as a singleton. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open ScalarCurve Filter

theorem merge01 : discrete 1 ≤ discrete 0 := by
  refine (tri_arc (const 0) (const 0) param (const 1)).le
    (((eventually_cofinite_ne 0).and (eventually_cofinite_ne 1)).mono fun t ht ↦ ?_)
    (z := 0) ?_
  · exact (tri_double ht.1 1).row0 ht.1.symm zero_ne_one ht.2
  exact (tri_chain 0 1).row1 zero_ne_one

theorem merge57 : discrete 7 ≤ discrete 5 := by
  refine (tri_arc (const 0) (const 0) param (const 0)).zero (fun t ht ↦ ?_) ?_
  · have h : Fits _ [(0,2),(0,1),(t,1)] := (tri_double ht 0).perm (.cons _ (.swap ..))
    exact h.row5 ht.symm
  exact Fits.row (i := 7) (tri_chain 0 0)

theorem merge67 : discrete 7 ≤ discrete 6 := by
  refine (tri_arc (const 0) (const 0) param param).zero (fun t ht ↦ ?_) ?_
  · exact (tri_double ht t).row6 ht.symm
  exact Fits.row (i := 7) (tri_chain 0 0)

end FiniteHilbert.Segre.Four
