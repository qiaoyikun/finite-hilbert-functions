import FiniteHilbert.MinorForms

/-! Laplace expansions with the rows and columns in increasing order. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

theorem four_det (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = M 0 0 * (M.submatrix ![1,2,3] ![1,2,3]).det -
      M 0 1 * (M.submatrix ![1,2,3] ![0,2,3]).det +
      M 0 2 * (M.submatrix ![1,2,3] ![0,1,3]).det -
      M 0 3 * (M.submatrix ![1,2,3] ![0,1,2]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have he : (Fin.succ : Fin 3 → Fin 4) = ![1,2,3] := by funext i; fin_cases i <;> rfl
  have h0 : Fin.succAbove (0 : Fin 4) = ![1,2,3] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.succAbove (1 : Fin 4) = ![0,2,3] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.succAbove (2 : Fin 4) = ![0,1,3] := by
    funext i; fin_cases i <;> rfl
  have h3 : Fin.succAbove (3 : Fin 4) = ![0,1,2] := by
    funext i; fin_cases i <;> rfl
  rw [he,h0,h1,h2,h3]
  norm_num
  ring

theorem five_det (M : Matrix (Fin 5) (Fin 5) ℂ) :
    M.det = M 0 0 * (M.submatrix ![1,2,3,4] ![1,2,3,4]).det -
      M 0 1 * (M.submatrix ![1,2,3,4] ![0,2,3,4]).det +
      M 0 2 * (M.submatrix ![1,2,3,4] ![0,1,3,4]).det -
      M 0 3 * (M.submatrix ![1,2,3,4] ![0,1,2,4]).det +
      M 0 4 * (M.submatrix ![1,2,3,4] ![0,1,2,3]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have he : (Fin.succ : Fin 4 → Fin 5) = ![1,2,3,4] := by funext i; fin_cases i <;> rfl
  have h0 : Fin.succAbove (0 : Fin 5) = ![1,2,3,4] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.succAbove (1 : Fin 5) = ![0,2,3,4] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.succAbove (2 : Fin 5) = ![0,1,3,4] := by
    funext i; fin_cases i <;> rfl
  have h3 : Fin.succAbove (3 : Fin 5) = ![0,1,2,4] := by
    funext i; fin_cases i <;> rfl
  have h4 : Fin.succAbove (4 : Fin 5) = ![0,1,2,3] := by
    funext i; fin_cases i <;> rfl
  rw [he,h0,h1,h2,h3,h4]
  norm_num
  ring

end FiniteHilbert.SymSq.Minors
