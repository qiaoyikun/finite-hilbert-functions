import FiniteHilbert.RationalEncoding
import FiniteHilbert.ParameterEquation
import FiniteHilbert.RationalRelations

/-!
# Rational descriptions of class invariants

From any table one obtains the class invariant by finitely many
rational formulas. Its shorter encoding and the inverse on the
encoded image are again piecewise rational over the prime field.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Projection
namespace FiniteHilbert.Parameters

theorem tableCode_twist (d : ℕ) (σ : ℂ ≃+* ℂ) (x : LawIndex d → ℂ) :
    tableCode d (σ ∘ x) = σ ∘ tableCode d x := by
  have h : Stable ⊥ ∅ (Fibers.graph (fun z ↦ rel d z ∩ normalLocus d)) :=
    fun τ hτ z hz ↦ ⟨(law_invariant ⊥ d).conjugate τ hτ _ _ hz.1,
      (normal_section ⊥ d).stable τ hτ _ hz.2⟩
  exact Codes.packed_twist h (normal_section ⊥ d).finite
    (fun j : Box d ↦ j.1.val) (fun j ↦ j.2.val) σ (fixes_prime σ) x

theorem tableCode_rational (d : ℕ) :
    PiecewiseRational ⊥ (fun x ↦ {tableCode d x}) :=
  Codes.rational_map (tableCode_graph d) (fun σ _ ↦ tableCode_twist d σ)

namespace LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)

theorem extend_twist (σ : ℂ ≃+* ℂ) (x : Coordinates H) :
    Codes.extend p.code_finite (σ ∘ x) = σ ∘ Codes.extend p.code_finite x :=
  Codes.extend_twist _ (code_stable ⊥ H) (fun τ _ ↦ values_twist p.rows τ)
    σ (fixes_prime σ) x

theorem extend_rational :
    PiecewiseRational ⊥ (fun x ↦ {Codes.extend p.code_finite x}) :=
  Codes.rational_map p.extend_graph (fun σ _ ↦ p.extend_twist σ)

theorem encode_rational :
    PiecewiseRational ⊥ (fun x ↦ {Codes.extend p.code_finite (tableCode (radicalDim H) x)}) := by
  apply Codes.rational_map p.encode_graph
  intro σ _ x
  simp only [Function.comp_apply,tableCode_twist,p.extend_twist]

def decode (z : Fin m ⊕ Unit → ℂ) : Set (Coordinates H) :=
  {x | ∃ a, p.encode a = z ∧ code a = x}

theorem decode_eq (a : Classes H) : p.decode (p.encode a) = {code a} := by
  ext x
  exact ⟨by rintro ⟨b,hb,rfl⟩; exact congrArg code (p.encode_injective hb),
    fun hx ↦ ⟨a,rfl,(Set.mem_singleton_iff.mp hx).symm⟩⟩

theorem decode_rational : PiecewiseRational ⊥ p.decode := by
  have he : p.decode = Codes.fibre (Set.range code) (Codes.extend p.code_finite) := by
    funext z
    ext x
    exact ⟨by rintro ⟨a,rfl,rfl⟩; exact ⟨Set.mem_range_self _,rfl⟩,
      by rintro ⟨⟨a,rfl⟩,rfl⟩; exact ⟨a,rfl,rfl⟩⟩
  rw [he]
  exact Codes.rational_inverse p.extend_graph (code_defined H)
    (fun σ _ ↦ p.extend_twist σ) (Codes.extend_injective p.code_finite)

theorem codeFibre_defined (k : Subfield ℂ) :
    DefinedOver k (Fibers.graph (Codes.fibre (Set.range code) (values p.rows))) :=
  (Codes.fibre_stable (code_stable k H) (fun σ _ ↦ values_twist p.rows σ)).defined
    (Codes.fibre_graph (code_range H) (values_graph p.rows))

theorem coefficients_rational {J : Type} [Fintype J] (q : J → ℕ) :
    PiecewiseRational ⊥ (fun u ↦ {fun j ↦ (p.polynomial u).coeff (q j)}) := by
  exact Codes.equation_rational (p.codeFibre_defined ⊥) p.code_finite q

end LinearParameters

end FiniteHilbert.Parameters
