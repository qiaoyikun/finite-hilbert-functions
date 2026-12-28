import FiniteHilbert.TwinBlocks
import FiniteHilbert.ChainLabels

/-! Five arrows from the collision of two simple eigenvalues, possibly in both pieces. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open ScalarCurve Filter

def half (t : ℂ) := t * 2⁻¹

theorem half_curve : ScalarCurve half := param.mul (const _)

theorem pair_roots {t : ℂ} (ht : t ≠ 0) :
    Records (piece (half t) ((half t)^2) 1) [(0,1),(t,1)] := by
  have hn : half t ≠ 0 := mul_ne_zero ht (inv_ne_zero (by norm_num))
  have he : half t + half t = t := by unfold half; ring
  simpa only [sub_self,he] using piece_roots (half t) hn

theorem pair_special : Records (piece (half 0) ((half 0)^2) 1) [(0,2)] := by
  simpa [half] using piece_block 0 (one_ne_zero : (1 : ℂ) ≠ 0)

theorem merge02 : discrete 2 ≤ discrete 0 := by
  refine (twin_arc (const 1) (const 0) (const 1) half_curve (half_curve.pow 2) (const 1)).le
    (((eventually_cofinite_ne 0).and (eventually_cofinite_ne 1)).mono fun t ht ↦ ?_)
    (z := 0) ?_
  · exact (twin_fits (piece_block 1 one_ne_zero) (pair_roots ht.1)).row0
      one_ne_zero ht.2.symm ht.1.symm
  exact (twin_fits (piece_block 1 one_ne_zero) pair_special).row2 one_ne_zero

theorem merge35 : discrete 5 ≤ discrete 3 := by
  have hr := pair_roots (one_ne_zero : (1 : ℂ) ≠ 0)
  refine (twin_arc half_curve (half_curve.pow 2) (const 1) (const (half 1))
    (const ((half 1)^2)) (const 1)).le
    (((eventually_cofinite_ne 0).and (eventually_cofinite_ne 1)).mono fun t ht ↦ ?_)
    (z := 0) ?_
  · have h : Fits _ [(0,1),(0,1),(t,1),(1,1)] :=
      (twin_fits (pair_roots ht.1) hr).perm (.cons _ (.swap ..))
    exact h.row3 ht.1.symm zero_ne_one ht.2
  exact (twin_fits pair_special hr).row5 zero_ne_one

theorem merge36 : discrete 6 ≤ discrete 3 := by
  refine (twin_arc half_curve (half_curve.pow 2) (const 1) (const 1) (const 0) (const 0)).le
    (((eventually_cofinite_ne 0).and (eventually_cofinite_ne 1)).mono fun t ht ↦ ?_)
    (z := 0) ?_
  · exact ((twin_fits (pair_roots ht.1) (piece_scalar 1)).perm List.perm_append_comm).row3
      one_ne_zero ht.2.symm ht.1.symm
  exact (twin_fits pair_special (piece_scalar 1)).row6 zero_ne_one

theorem mergeEight : discrete 10 ≤ discrete 8 := by
  refine (twin_arc half_curve (half_curve.pow 2) (const 1)
    half_curve (half_curve.pow 2) (const 1)).zero (fun t ht ↦ ?_) ?_
  · have h : Fits _ [(0,1),(0,1),(t,1),(t,1)] :=
      (twin_fits (pair_roots ht) (pair_roots ht)).perm (.cons _ (.swap ..))
    exact h.row8 ht.symm
  exact Fits.row (i := 10) (twin_fits pair_special pair_special)

theorem mergeNine : discrete 11 ≤ discrete 9 := by
  refine (twin_arc half_curve (half_curve.pow 2) (const 1) (const 0) (const 0) (const 0)).zero
    (fun t ht ↦ ?_) ?_
  · exact ((twin_fits (pair_roots ht) (piece_scalar 0)).perm List.perm_append_comm).row9 ht.symm
  exact Fits.row (i := 11) (twin_fits pair_special (piece_scalar 0))

end FiniteHilbert.Segre.Four
