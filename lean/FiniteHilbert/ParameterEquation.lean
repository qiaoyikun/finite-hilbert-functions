import FiniteHilbert.PrimitiveCoordinate
import FiniteHilbert.EquationGraph

/-!
# Polynomial equation over the linear parameters

The last entry of the complete invariant is a simple root. Over
each base point the roots are in bijection with the unmarked classes
above it. All coefficients vary constructibly.
-/

noncomputable section
open HilbertModality FiniteHilbert.Projection Polynomial
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m) (u : Fin m → ℂ)

def polynomial : ℂ[X] := Codes.equation (p.code_finite u)

theorem monic : (p.polynomial u).Monic :=
  Codes.equation_monic _

theorem separable : (p.polynomial u).Separable :=
  Codes.equation_separable _

theorem degree : (p.polynomial u).natDegree = (p.fibre u).ncard := by
  rw [polynomial,Codes.equation_degree,linearCode_fibre,Set.ncard_image_of_injective _ code_injective]
  rfl

theorem roots (t : ℂ) :
    (p.polynomial u).eval t = 0 ↔ ∃ a, p.project a = u ∧ p.lastValue a = t := by
  rw [polynomial,Codes.equation_roots]
  constructor
  · rintro ⟨_,⟨⟨a,rfl⟩,ha⟩,he⟩
    refine ⟨a,ha,?_⟩
    change p.project a = u at ha
    rw [lastValue,ha]
    exact he
  rintro ⟨a,rfl,rfl⟩
  exact ⟨code a,⟨⟨a,rfl⟩,rfl⟩,rfl⟩

theorem root_unique (t : ℂ) :
    (p.polynomial u).eval t = 0 ↔ ∃! a, p.project a = u ∧ p.lastValue a = t := by
  rw [p.roots]
  refine ⟨?_,fun h ↦ h.exists⟩
  rintro ⟨a,rfl,rfl⟩
  refine ⟨a,⟨rfl,rfl⟩,fun b hb ↦ p.encode_injective ?_⟩
  rw [p.encode_eq,p.encode_eq,hb.1,hb.2]

theorem polynomial_mem (k : Subfield ℂ) (j : ℕ) :
    (p.polynomial u).coeff j ∈ (IntermediateField.adjoin k (Set.range u)).toSubfield :=
  Codes.equation_coeff_mem (Codes.fibre_stable (code_stable k H)
    (fun σ _ ↦ values_twist p.rows σ)) p.code_finite u j

theorem polynomial_lifts (k : Subfield ℂ) :
    p.polynomial u ∈ Polynomial.lifts (IntermediateField.adjoin k (Set.range u)).toSubfield.subtype :=
  Codes.equation_lifts (Codes.fibre_stable (code_stable k H)
    (fun σ _ ↦ values_twist p.rows σ)) p.code_finite u

theorem coefficients_graph {J : Type} [Fintype J] (q : J → ℕ) :
    ConstructibleMap (fun u j ↦ (p.polynomial u).coeff (q j)) :=
  Codes.equation_graph (Codes.fibre_graph (code_range H) (values_graph p.rows)) p.code_finite q

theorem range_eq :
    Set.range p.encode = {z | (p.polynomial (z ∘ Sum.inl)).eval (z (.inr ())) = 0} := by
  ext z
  rw [Set.mem_setOf_eq,p.roots]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl,rfl⟩
  rintro ⟨a,ha,he⟩
  exact ⟨a,by rw [p.encode_eq,ha,he,Line.join_proj]⟩

end FiniteHilbert.Parameters.LinearParameters
