import FiniteHilbert.MixedDeterminant
import FiniteHilbert.PencilOutputs
import FiniteHilbert.SingularLocus

/-! The ternary determinant cubic has a repeated factor for every rectangular change. -/
noncomputable section
open Matrix HilbertModality HilbertModality.Conics FiniteHilbert.Pencils FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def ternary (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) :=
  outputFamily (law (pull model f g))

def combine (g : Module.End ℂ (Vec 2)) (a b : ℂ) : Module.Dual ℂ (Vec 2) :=
  (a • RegularPencil.first + b • RegularPencil.second : Module.Dual ℂ (Vec 2)).comp g

theorem combine_apply (g : Module.End ℂ (Vec 2)) (a b : ℂ) (x : Vec 2) :
    combine g a b x = a * g x 0 + b * g x 1 := rfl

theorem pull_form (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) (a b : ℂ) (w : V) :
    form a b w (ternary f g) =
      combine g a b (tensor model (f (coords.symm w)) (f (coords.symm w))) := by
  unfold form ternary outputFamily
  dsimp only
  rw [law_tensor,Quad.front_left,Quad.back_right,tensor_pull]
  rfl

theorem pull_polar (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) (a b : ℂ) (v w : V) :
    Pencils.polar a b v w (ternary f g) =
      2 * combine g a b (tensor model (f (coords.symm v)) (f (coords.symm w))) := by
  simp only [Pencils.polar,pull_form,map_add,LinearMap.add_apply]
  rw [tensor_symm model (f (coords.symm w)) (f (coords.symm v))]
  ring

def samples (f : Vec 3 →ₗ[ℂ] Vec 4) (i : Fin 3) :=
  f (coords.symm (![Pencils.X,Pencils.Y,Pencils.Z] i))

theorem gram_pull (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) (a b : ℂ) :
    let c := combine g a b ![1,0]
    let d := combine g a b ![0,1]
    gram a b (ternary f g) = (mixed (samples f) c d)ᵀ * core c * mixed (samples f) c d := by
  dsimp only
  apply Matrix.ext
  intro i j
  rw [mixed_entry,gram,Matrix.of_apply,pull_polar,expand_pair,tensor_model]
  simp only [samples,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem repeated (f : Vec 3 →ₗ[ℂ] Vec 4) (g : Module.End ℂ (Vec 2)) :
    ∃ p q r s : ℂ, ∀ a b, detAt a b (ternary f g) = (a*p+b*q)^2*(a*r+b*s) := by
  let P := (mixed (samples f) 1 0).det
  let Q := (mixed (samples f) 0 1).det
  refine ⟨g ![1,0] 0*P+g ![0,1] 0*Q,g ![1,0] 1*P+g ![0,1] 1*Q,
    -8*g ![1,0] 0,-8*g ![1,0] 1,fun a b ↦ ?_⟩
  rw [detAt,gram_pull,mixed_det,combine_apply,combine_apply]
  unfold P Q
  ring

end FiniteHilbert.SingularPencil.FourVariables
