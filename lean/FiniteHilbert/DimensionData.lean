import FiniteHilbert.DerivationDimension

/-! Going from a single computed dimension to the three intrinsic numbers. -/

open HilbertModality
namespace FiniteHilbert.Calculator

structure Dimensions where
  presentation : ℕ
  law : ℕ
  derivations : ℕ
deriving Repr, DecidableEq

def dimensionData (H : HF) (p : ℕ) : Dimensions :=
  let d := radicalDim H
  let r := embDim H * d - p
  ⟨p,d^2-r,r⟩

variable {H : HF}

noncomputable def dimensionsOf (a : Classes H) : Dimensions :=
  ⟨Presentation.fiberDimension a,orbitDimension a,derivations a⟩

theorem dimensionData_spec (a : Classes H) {p : ℕ} (hp : Presentation.fiberDimension a = p) :
    dimensionData H p = dimensionsOf a := by
  have hd : p + derivations a = embDim H * radicalDim H := by
    rw [← hp]
    exact (class_dimensions a _ (lawOrbit_refl _)).2
  have hl : orbitDimension a + derivations a = radicalDim H ^ 2 :=
    (class_dimensions a _ (lawOrbit_refl _)).1
  simp only [dimensionData,dimensionsOf,Dimensions.mk.injEq]
  omega

end FiniteHilbert.Calculator
