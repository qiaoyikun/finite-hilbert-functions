import FiniteHilbert.TernaryRestriction

/-! Reading the ternary form after a rectangular change of coordinates. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables
namespace FiniteHilbert.Segre.Four

open scoped Classical
open HilbertModality.Conics FiniteHilbert.Pencils

variable {A : Projection 4 2}

theorem section_form (f : Vec 3 →ₗ[ℂ] Vec 4) (g : End ℂ (Vec 2)) (a b : ℂ) (v : V) :
    form a b v (outputFamily (law (pull A f g))) =
      combine g a b (tensor A (f (coords.symm v)) (f (coords.symm v))) := by
  unfold form outputFamily
  dsimp only
  rw [law_tensor,Quad.front_left,Quad.back_right,tensor_pull]
  rfl

end FiniteHilbert.Segre.Four
