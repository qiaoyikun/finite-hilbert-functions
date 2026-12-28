import FiniteHilbert.IntegerBlocks
import FiniteHilbert.TwinBlocks
import FiniteHilbert.ChainLabels

/-! The integer representatives of the twelve regular fixed classes. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

def regularMatrices : Fin 12 → MatrixPair :=
  ![twinsZ 1 2 1 1, tripleZ 1, twinsZ 1 1 0 1, twinsZ 0 2 1 1, fourthZ,
    twinsZ 1 1 1 1, twinsZ 1 1 0 0, tripleZ 0, twinsZ 0 1 0 0, twinsZ 0 1 1 1,
    twinsZ 1 0 0 1, twinsZ 1 0 0 0]

theorem regular_integral (i : Fin 12) :
    law (regularMatrices i).realize ∈ orbit (discrete i) := by
  have h : Records (piece 1 1 1) [(0,1),(2,1)] := by
    simpa [one_add_one_eq_two] using piece_roots 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  have h' : Records (piece 2 1 1) [(1,1),(3,1)] := by
    convert piece_roots 2 (one_ne_zero : (1 : ℂ) ≠ 0) using 1 <;> norm_num
  have h0 := piece_block 0 (one_ne_zero : (1 : ℂ) ≠ 0)
  have h1 := piece_block 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  fin_cases i <;> simp [regularMatrices,twins_model,triple_model,fourth_model]
  · exact (twin_fits h0 h').row0 zero_ne_one (by norm_num) (by norm_num)
  · exact (tri_chain 0 1).row1 zero_ne_one
  · exact (twin_fits h0 h1).row2 zero_ne_one
  · exact (twin_fits (piece_scalar 0) h').row3 zero_ne_one (by norm_num) (by norm_num)
  · exact Fits.row (i := 4) four_chain
  · exact (twin_fits h0 h).row5 (by norm_num)
  · exact (twin_fits h0 (piece_scalar 1)).row6 zero_ne_one
  · exact Fits.row (i := 7) (tri_chain 0 0)
  · exact (twin_fits (piece_scalar 0) (piece_scalar 1)).row8 zero_ne_one
  · exact (twin_fits (piece_scalar 0) h).row9 (by norm_num)
  · exact Fits.row (i := 10) (twin_fits h0 h0)
  · exact Fits.row (i := 11) (twin_fits h0 (piece_scalar 0))

end FiniteHilbert.Segre.Four
