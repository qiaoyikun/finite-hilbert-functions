import FiniteHilbert.RepeatedSpan

/-! A nonzero three by three sample for the essential singular class. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

def essentialMatrix (a b : ℂ) : Mat :=
  !![0,a,b,0; a,0,0,0; b,0,0,0; 0,0,0,a]

theorem presents_essential : Presents model essentialMatrix := by
  intro x y a b
  simp [tensor_model,essentialMatrix,mulVec,dotProduct,Fin.sum_univ_four]
  ring

def pair3 : Fin 3 → Fin 4 × Fin 4 := ![(2,2),(1,2),(1,1)]
def argument3 : Fin 3 → ℂ × ℂ := ![(1,0),(1,1),(1,-1)]

theorem essential_sample : (grid pair3 argument3 essentialMatrix).det = 2 := by
  have he : grid pair3 argument3 essentialMatrix =
      !![-1,-1,-1; 0,1,-1; 0,-1,-1] := by
    apply Matrix.ext
    intro i j
    rw [grid,Matrix.of_apply,adjugate_fin_succ_eq_det_submatrix]
    fin_cases i <;> fin_cases j <;>
      simp [pair3,argument3,essentialMatrix,det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ] <;>
      norm_num
  rw [he,det_fin_three]
  simp
  norm_num

theorem eight_excludes : ¬point ≤ discrete 8 := by
  intro h
  have ht := eight_span.test (presents_repeated 1) presents_essential repeated_eight
    representative h (show 2 < 3 by decide) pair3 argument3
  rw [essential_sample] at ht
  norm_num at ht

end FiniteHilbert.Segre.Four
