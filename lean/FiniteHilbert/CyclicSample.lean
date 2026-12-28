import FiniteHilbert.RepeatedSpan
import FiniteHilbert.FourMerge

/-! Four independent entries of the adjugate of the four-block pencil. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

def cyclicMatrix (a b : ℂ) : Mat :=
  !![0,0,0,a; 0,0,a,b; 0,a,b,0; a,b,0,0]

theorem presents_four : Presents (four 0 0) cyclicMatrix := by
  intro x y a b
  simp [four,tensor_pencil,Gram.form,fourA,fourB,cyclicMatrix,mulVec,dotProduct,Fin.sum_univ_four]
  ring

def pair4 : Fin 4 → Fin 4 × Fin 4 := ![(0,3),(0,2),(0,1),(0,0)]
def argument4 : Fin 4 → ℂ × ℂ := ![(1,0),(1,1),(1,-1),(0,1)]

theorem cyclic_sample : (grid pair4 argument4 cyclicMatrix).det = 2 := by
  have he : grid pair4 argument4 cyclicMatrix =
      !![1,1,1,0; 0,-1,1,0; 0,1,1,0; 0,-1,1,-1] := by
    apply Matrix.ext
    intro i j
    rw [grid,Matrix.of_apply,adjugate_fin_succ_eq_det_submatrix]
    fin_cases i <;> fin_cases j <;>
      simp [pair4,argument4,cyclicMatrix,det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ] <;>
      norm_num
  rw [he,det_succ_column_zero,Fin.sum_univ_four]
  simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ]
  norm_num

theorem three_excludes : ¬discrete 4 ≤ discrete 3 := by
  intro h
  have ht := (three_span 2).test (presents_repeated 2) presents_four three_model
    four_model h (show 3 < 4 by decide) pair4 argument4
  rw [cyclic_sample] at ht
  norm_num at ht

end FiniteHilbert.Segre.Four
