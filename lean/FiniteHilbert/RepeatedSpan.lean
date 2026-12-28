import FiniteHilbert.RepeatedPencils
import FiniteHilbert.AdjugateRank

/-! At most three independent ternary minors for (11)11, and at most two for (11)(11). -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

theorem three_span (z : ℂ) : Adjugates (repeatedMatrix z) 3 := by
  refine ⟨![diagonal ![1,1,0,0],diagonal ![0,0,1,0],diagonal ![0,0,0,1]],
    fun a b ↦ ⟨![a*(a+b)*(a+z*b),a*a*(a+z*b),a*a*(a+b)],?_⟩⟩
  rw [repeatedMatrix,cofactors,Fin.sum_univ_three]
  simp only [Matrix.cons_val,← Matrix.diagonal_smul,Matrix.diagonal_add]
  apply congrArg (fun v : Vec 4 ↦ Matrix.diagonal v)
  funext i
  fin_cases i <;> simp

theorem eight_span : Adjugates (repeatedMatrix 1) 2 := by
  refine ⟨![diagonal ![1,1,0,0],diagonal ![0,0,1,1]],
    fun a b ↦ ⟨![a*(a+b)*(a+b),a*a*(a+b)],?_⟩⟩
  rw [repeatedMatrix,cofactors,Fin.sum_univ_two]
  simp only [Matrix.cons_val,← Matrix.diagonal_smul,Matrix.diagonal_add]
  apply congrArg (fun v : Vec 4 ↦ Matrix.diagonal v)
  funext i
  fin_cases i <;> simp

end FiniteHilbert.Segre.Four
