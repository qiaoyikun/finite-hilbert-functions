import FiniteHilbert.CommonRadical

/-! A restriction giving the second ternary orbit, with the outputs interchanged. -/
noncomputable section
open HilbertModality HilbertModality.Conics FiniteHilbert.Pencils FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def sectionMap : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun x := ![x 0,x 0/2,x 1/2,x 2]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
  map_smul' := by intros; funext i; fin_cases i <;> simp [mul_div_assoc]

def swap : Vec 2 →ₗ[ℂ] Vec 2 where
  toFun x := ![x 1,x 0]
  map_add' := by intros; funext i; fin_cases i <;> simp
  map_smul' := by intros; funext i; fin_cases i <;> simp

theorem section_square (x : Vec 3) :
    two (tensor (pull model sectionMap swap) x x) = shape 1 (coords x) := by
  rw [tensor_pull,tensor_model]
  change (x 0*(x 1/2) + (x 1/2)*x 0,
    x 0*(x 0/2) + (x 0/2)*x 0 + x 2*x 2) = (x 0*x 1,x 0^2+x 2^2)
  congr 1 <;> ring

theorem second_below : old 1 ≤ point := by
  obtain ⟨A,_,hA,ho⟩ := output_witness 1
  have he : pull model sectionMap swap = A := by
    apply squares_ext
    intro x
    apply two.injective
    rw [← tensor_apply,section_square,← hA,LinearEquiv.symm_apply_apply]
  rw [old_test ho,← he]
  exact Restricts.of_pull _ _ _

end FiniteHilbert.SingularPencil.FourVariables
