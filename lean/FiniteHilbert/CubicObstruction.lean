import FiniteHilbert.TernaryAdjugate
import FiniteHilbert.SplitThreeOne
import FiniteHilbert.TernarySectionTest

/-! Every ternary determinant of (22) has a repeated factor. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

def balancedMatrix (a b : ℂ) : Mat :=
  !![0,a,0,0; a,0,0,b; 0,0,0,a; 0,b,a,0]

theorem presents_ten : Presents (balance 0) balancedMatrix := by
  intro x y a b
  simp [balance,tensor_pencil,Gram.form,balancedMatrix,mulVec,dotProduct,Fin.sum_univ_four]
  ring

def crossTerm : Mat := !![0,0,-1,0; 0,0,0,0; -1,0,0,0; 0,0,0,0]

theorem balanced_adjugate (a b : ℂ) : (balancedMatrix a b).adjugate =
    a^2 • (a • balancedMatrix 1 0 + b • crossTerm) := by
  apply Matrix.ext
  intro i j
  rw [adjugate_fin_succ_eq_det_submatrix]
  fin_cases i <;> fin_cases j <;>
    simp [balancedMatrix,crossTerm,det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring_nf <;> simp

theorem balanced_factor (f : Vec 3 →ₗ[ℂ] Vec 4) (g : End ℂ (Vec 2)) :
    ∃ p q r s : ℂ, ∀ a b, Pencils.detAt a b (Pencils.outputFamily
      (law (pull (balance 0) f g))) = (a*p+b*q)^2*(a*r+b*s) := by
  let X := (padded f).adjugate
  let u := (X * balancedMatrix 1 0 * Xᵀ) 0 0
  let v := (X * crossTerm * Xᵀ) 0 0
  refine ⟨g ![1,0] 0,g ![1,0] 1,8*(g ![1,0] 0*u+g ![0,1] 0*v),
    8*(g ![1,0] 1*u+g ![0,1] 1*v),fun a b ↦ ?_⟩
  rw [presents_ten.restriction,balanced_adjugate]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,combine_apply,X,u,v]
  ring

theorem ten_excludes : ¬old 0 ≤ discrete 10 := by
  intro h
  refine Pencils.disc_test.nonzero 0 (by decide)
    (section_test Pencils.disc_poly balance_special h ?_)
  intro f g
  obtain ⟨p,q,r,s,he⟩ := balanced_factor f g
  exact disc_repeated he

end FiniteHilbert.Segre.Four
