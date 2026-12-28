import FiniteHilbert.PencilSectionForm
import FiniteHilbert.PencilFrames

/-! The cubic determinant of a ternary restriction as a linear functional on the adjugate. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

def Presents (A : Projection 4 2) (F : ℂ → ℂ → Mat) :=
  ∀ (x y : Vec 4) (a b : ℂ),
    a*tensor A x y 0 + b*tensor A x y 1 = x ⬝ᵥ F a b *ᵥ y

def columns4 (v : Fin 4 → Vec 4) : Mat := Matrix.of fun i j ↦ v j i

theorem sandwich (v : Fin 4 → Vec 4) (F : Mat) (i j : Fin 4) :
    ((columns4 v)ᵀ * F * columns4 v) i j = v i ⬝ᵥ F *ᵥ v j := by
  rw [dotProduct_mulVec]
  rfl

def padded (f : Vec 3 →ₗ[ℂ] Vec 4) : Mat := columns4 (Fin.cons 0 (FourVariables.samples f))

variable {A : Projection 4 2} {F : ℂ → ℂ → Mat}

theorem Presents.gram (h : Presents A F) (f : Vec 3 →ₗ[ℂ] Vec 4) (g : End ℂ (Vec 2))
    (a b : ℂ) :
    let c := combine g a b ![1,0]
    let d := combine g a b ![0,1]
    Pencils.gram a b (Pencils.outputFamily (law (pull A f g))) =
      (2 : ℂ) • ((padded f)ᵀ * F c d * padded f).submatrix Fin.succ Fin.succ := by
  dsimp only
  apply Matrix.ext
  intro i j
  rw [Pencils.gram,Matrix.of_apply,Pencils.polar,smul_apply,submatrix_apply,padded,
    sandwich,Fin.cons_succ,Fin.cons_succ,← h]
  simp only [section_form,map_add,LinearMap.add_apply]
  rw [tensor_symm A (f (coords.symm (![Pencils.X,Pencils.Y,Pencils.Z] j)))
    (f (coords.symm (![Pencils.X,Pencils.Y,Pencils.Z] i)))]
  simp only [FourVariables.samples,smul_eq_mul]
  rw [expand_pair (combine g a b)
    (tensor A (f (coords.symm (![Pencils.X,Pencils.Y,Pencils.Z] i)))
      (f (coords.symm (![Pencils.X,Pencils.Y,Pencils.Z] j))))]
  ring

theorem minor_zero (M : Mat) : (M.submatrix Fin.succ Fin.succ).det = M.adjugate 0 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_zero]
  simp

theorem Presents.restriction (h : Presents A F) (f : Vec 3 →ₗ[ℂ] Vec 4)
    (g : End ℂ (Vec 2)) (a b : ℂ) :
    let c := combine g a b ![1,0]
    let d := combine g a b ![0,1]
    let X := (padded f).adjugate
    Pencils.detAt a b (Pencils.outputFamily (law (pull A f g))) =
      8 * (X * (F c d).adjugate * Xᵀ) 0 0 := by
  dsimp only
  rw [Pencils.detAt,h.gram,det_smul,minor_zero,adjugate_mul_distrib,
    adjugate_mul_distrib,← adjugate_transpose,← Matrix.mul_assoc]
  norm_num

end FiniteHilbert.Segre.Four
