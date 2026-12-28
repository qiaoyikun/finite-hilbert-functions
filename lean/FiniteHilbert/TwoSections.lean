import FiniteHilbert.TernarySectionTest
import FiniteHilbert.SplitThreeOne
import FiniteHilbert.TwinBlocks

/-! Singular specializations of the two smallest regular one-root classes. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables
namespace FiniteHilbert.Segre.Four

open scoped Classical
open HilbertModality.Conics FiniteHilbert.Pencils
open Complex

def tenSection : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun x := ![x 1/4,x 0+I*x 2,x 1/4,x 0-I*x 2]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

def tenOutputs : End ℂ (Vec 2) where
  toFun x := ![x 0,x 1/2]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
  map_smul' := by intros; funext i; fin_cases i <;> simp [mul_div_assoc]

theorem ten_second : old 1 ≤ discrete 10 := by
  refine section_of balance_special tenSection tenOutputs fun x ↦ ?_
  rw [balance,tensor_pencil]
  let y := tenSection x
  change ((Gram.form (R := ℂ) ⟨0,1,0,0,0,0,0,0,1,0⟩ y y),
    Gram.form (R := ℂ) ⟨0,0,0,0,0,0,1,0,0,0⟩ y y/2) =
    (x 0*x 1,x 0^2+x 2^2)
  simp [Gram.form,y,tenSection,Prod.ext_iff]
  constructor <;> ring_nf
  simp [I_sq]

def elevenSection : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun x := ![0,x 2,x 0/2,x 1]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
  map_smul' := by intros; funext i; fin_cases i <;> simp [mul_div_assoc]

theorem eleven_model : law (twin 0 0 1 0 0 0) ∈ orbit (discrete 11) :=
  Fits.row (i := 11) (twin_fits (piece_block 0 one_ne_zero) (piece_scalar 0))

theorem eleven_third : old 2 ≤ discrete 11 := by
  refine section_of eleven_model elevenSection LinearMap.id fun x ↦ ?_
  rw [tensor_twin]
  let y := elevenSection x
  change (hyper y y,lower 0 0 1 0 0 0 y y) = (x 0*x 1,x 2^2)
  simp [hyper,lower,y,elevenSection,Prod.ext_iff]
  constructor <;> ring

end FiniteHilbert.Segre.Four
