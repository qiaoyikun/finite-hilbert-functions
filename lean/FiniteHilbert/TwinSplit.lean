import FiniteHilbert.TwinBlocks
import FiniteHilbert.ChainLabels

/-! Five arrows obtained by splitting a single Jordan block at a fixed root. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open ScalarCurve Filter

theorem split03 : discrete 3 ≤ discrete 0 := by
  refine (twin_arc (const 0) (const 0) param (const 2) (const (1^2)) (const 1)).zero
    (fun t ht ↦ ?_) ?_
  · exact (twin_fits (piece_block _ ht) (piece_roots 2 one_ne_zero)).row0
      (by norm_num) (by norm_num) (by norm_num)
  exact (twin_fits (piece_scalar _) (piece_roots 2 one_ne_zero)).row3
    (by norm_num) (by norm_num) (by norm_num)

theorem split26 : discrete 6 ≤ discrete 2 := by
  refine (twin_arc (const 0) (const 0) (const 1) (const 1) (const 0) param).zero
    (fun t ht ↦ ?_) ?_
  · exact (twin_fits (piece_block _ one_ne_zero) (piece_block _ ht)).row2 zero_ne_one
  exact (twin_fits (piece_block _ one_ne_zero) (piece_scalar _)).row6 zero_ne_one

theorem split59 : discrete 9 ≤ discrete 5 := by
  have hz : Records (piece 1 (1^2) 1) [(0,1),(2,1)] := by
    simpa [one_add_one_eq_two] using piece_roots 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  refine (twin_arc (const 0) (const 0) param (const 1) (const (1^2)) (const 1)).zero
    (fun t ht ↦ ?_) ?_
  · exact (twin_fits (piece_block 0 ht) hz).row5 (by norm_num)
  exact (twin_fits (piece_scalar 0) hz).row9 (by norm_num)

theorem split68 : discrete 8 ≤ discrete 6 := by
  refine (twin_arc (const 0) (const 0) param (const 1) (const 0) (const 0)).zero
    (fun t ht ↦ ?_) ?_
  · exact (twin_fits (piece_block _ ht) (piece_scalar _)).row6 zero_ne_one
  exact (twin_fits (piece_scalar _) (piece_scalar _)).row8 zero_ne_one

theorem splitTen : discrete 11 ≤ discrete 10 := by
  refine (twin_arc (const 0) (const 0) (const 1) (const 0) (const 0) param).zero
    (fun t ht ↦ ?_) ?_
  · exact Fits.row (i := 10) (twin_fits (piece_block _ one_ne_zero) (piece_block _ ht))
  exact Fits.row (i := 11) (twin_fits (piece_block _ one_ne_zero) (piece_scalar _))

end FiniteHilbert.Segre.Four
