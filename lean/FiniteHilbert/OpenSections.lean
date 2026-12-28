import FiniteHilbert.TernarySectionTest
import FiniteHilbert.SplitFour
import FiniteHilbert.TwinBlocks

/-! The ternary open orbit reached from both (31) and (11)(11). -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables
namespace FiniteHilbert.Segre.Four

open scoped Classical
open HilbertModality.Conics FiniteHilbert.Pencils
open Complex

def sevenSection : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun x := ![x 1/2,x 0,x 1,x 2]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
  map_smul' := by intros; funext i; fin_cases i <;> simp [mul_div_assoc]

def sevenOutputs : End ℂ (Vec 2) where
  toFun x := ![x 1/2,x 0]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
  map_smul' := by intros; funext i; fin_cases i <;> simp [mul_div_assoc]

theorem seven_open : old 0 ≤ discrete 7 := by
  refine section_of three_one_model sevenSection sevenOutputs fun x ↦ ?_
  rw [tri,tensor_pencil]
  change ((triB 0 0 0 0).form (sevenSection x) (sevenSection x) / 2,
    (triA 0 0 0).form (sevenSection x) (sevenSection x)) =
    (x 0*x 1,x 0^2+x 1^2+x 2^2)
  simp [triB,triA,Gram.form,sevenSection,Prod.ext_iff]
  constructor <;> ring

def eightSection : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun x := ![x 0+x 1+I*x 2,x 0+x 1-I*x 2,x 0-x 1+I*x 2,x 0-x 1-I*x 2]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

def eightOutputs : End ℂ (Vec 2) where
  toFun x := ![(x 0-2*x 1)/8,x 0/4]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

theorem eight_model : law (twin 0 0 0 1 0 0) ∈ orbit (discrete 8) :=
  (twin_fits (piece_scalar 0) (piece_scalar 1)).row8 zero_ne_one

theorem eight_open : old 0 ≤ discrete 8 := by
  refine section_of eight_model eightSection eightOutputs fun x ↦ ?_
  rw [tensor_twin]
  let y := eightSection x
  change ((hyper y y-2*lower 0 0 0 1 0 0 y y)/8,hyper y y/4) =
    (x 0*x 1,x 0^2+x 1^2+x 2^2)
  simp [hyper,lower,y,eightSection,Prod.ext_iff]
  constructor <;> ring_nf
  simp [I_sq]
  ring

end FiniteHilbert.Segre.Four
