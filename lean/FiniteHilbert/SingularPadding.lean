import FiniteHilbert.IntegerLinearization
import FiniteHilbert.CommonRadical

/-! The essential singular pencil and eight extensions by a common radical. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

open SingularPencil.FourVariables

def essentialZ : MatrixPair :=
  ⟨⟨0,1,0,0,0,0,0,0,0,1⟩,⟨0,0,1,0,0,0,0,0,0,0⟩⟩

theorem essential_integral : law essentialZ.realize ∈ orbit point := by
  apply MatrixPair.of_squares representative (one_ne_zero : (1 : ℂ) ≠ 0)
  intro v
  rw [tensor_model,one_smul]
  simp [essentialZ,Gram.map,Gram.form]

def dropLast : Vec 4 →ₗ[ℂ] Vec 3 where
  toFun v := ![v 0,v 1,v 2]
  map_add' := by intros; funext i; fin_cases i <;> rfl
  map_smul' := by intros; funext i; fin_cases i <;> rfl

def putZero : Vec 3 →ₗ[ℂ] Vec 4 where
  toFun v := ![v 0,v 1,v 2,0]
  map_add' := by intros; funext i; fin_cases i <;> simp
  map_smul' := by intros; funext i; fin_cases i <;> simp

theorem drop_zero (v : Vec 3) : dropLast (putZero v) = v := by
  funext i; fin_cases i <;> rfl

theorem extended_orbit {i : Fin 8} {A : Projection 3 2}
    (ha : law A ∈ orbit (Pencils.outputDiagram (Fixed.pencils.enum i))) :
    law (pull A dropLast LinearMap.id) ∈ orbit (old i) := by
  let z : Locus [1,4,2] := ⟨_,mem (by decide) (by decide)
    (split_surj (surj_of_orbit ha) drop_zero)⟩
  have hb : law (pull A dropLast LinearMap.id) ∈ orbit (ofLaw z) := law_in_orbit z
  have hadd : Adds (Pencils.outputDiagram (Fixed.pencils.enum i)) (ofLaw z) :=
    ⟨_,_,ha,hb,split_mutual A drop_zero⟩
  have he : old i = ofLaw z := hadd.eq (by decide) (by decide) (by decide)
  rw [he]
  exact hb

end FiniteHilbert.Segre.Four
