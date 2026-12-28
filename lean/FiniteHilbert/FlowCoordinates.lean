import FiniteHilbert.FlowForms
import FiniteHilbert.FreeCoordinates

/-!
# Coordinate projections for tuples of forms

On a linear space of tuples of homogeneous forms, some collection of
monomial coefficients gives linear coordinates.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

def formCoeffs (n d : ℕ) : Forms n d →ₗ[ℂ] (↥(Exponents n d) → ℂ) where
  toFun f m := MvPolynomial.coeff m.val f.val
  map_add' _ _ := funext fun _ ↦ MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ ↦ MvPolynomial.coeff_smul _ _ _

theorem coeffs_injective (n d : ℕ) : Function.Injective (formCoeffs n d) := by
  intro f g h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree = d
  · exact congrFun h ⟨m,hm⟩
  rw [((mem_homogeneousSubmodule d _).mp f.property).coeff_eq_zero hm,
    ((mem_homogeneousSubmodule d _).mp g.property).coeff_eq_zero hm]

def tupleCoeffs (n d r : ℕ) :
    (Fin r → Forms n d) →ₗ[ℂ] (Fin r × ↥(Exponents n d) → ℂ) where
  toFun f u := formCoeffs n d (f u.1) u.2
  map_add' _ _ := funext fun _ ↦ MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ ↦ MvPolynomial.coeff_smul _ _ _

theorem coefficients_determine (S : Submodule ℂ (Fin r → Forms n d)) :
    ∃ j : Fin (finrank ℂ S) → Fin r × ↥(Exponents n d),
    ∀ f ∈ S, ∀ g ∈ S, (∀ i, tupleCoeffs _ _ _ f (j i) = tupleCoeffs _ _ _ g (j i)) → f = g := by
  letI := Fintype.ofEquiv _ (multisetEquiv n d)
  let L := (tupleCoeffs n d r).comp S.subtype
  have hi : Function.Injective L := by
    intro f g h
    exact Subtype.ext (funext fun i ↦ coeffs_injective n d (funext fun m ↦ congrFun h (i,m)))
  obtain ⟨j,e,he⟩ := Coordinates.projections (V := ↥S) (ι := Fin r × ↥(Exponents n d)) L hi
  refine ⟨j,fun f hf g hg h ↦ ?_⟩
  have h' : e ⟨f,hf⟩ = e ⟨g,hg⟩ := by
    funext i
    rw [he,he]
    exact h i
  exact congrArg Subtype.val (e.injective h')

end FiniteHilbert.Terminal.Flow
