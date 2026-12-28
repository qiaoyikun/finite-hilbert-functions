import FiniteHilbert.SignedQuotient
import FiniteHilbert.SignedFields
import FiniteHilbert.QuarticFields

/-!
# The square parameter of the unsigned orbit
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

open Parameters Descent

theorem forget_move (σ : ℂ ≃+* ℂ) (v : Vertex) :
    forget (v.move σ) = (forget v).move σ := by
  rcases v with _|_|_|_|(_|t) <;>
    simp [Vertex.move,forget,forgetParameter,TerminalQuartic.Vertex.move]
  split <;> simp [TerminalQuartic.special,map_ofNat]

theorem project_twist (σ : ℂ ≃+* ℂ) (X : Classes H) :
    project (twistOrder σ H X) = twistOrder σ TerminalQuartic.H (project X) := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  rw [twist_diagram,project_diagram,project_diagram,TerminalQuartic.twist_diagram,forget_move]

theorem project_invariant (v : Vertex) :
    ScalarInvariant (project (diagram v)) (v.value^2) := by
  intro σ
  rw [← project_twist,project_fiber,involution_diagram,twist_diagram,map_pow]
  rcases v with _|_|_|_|(_|t) <;>
    simp [Vertex.move,Vertex.value,Vertex.reverse,sq_eq_sq_iff_eq_or_eq_neg]

variable (k : Subfield ℂ)

theorem project_moduli (v : Vertex) :
    moduliField k (project (diagram v)) = (IntermediateField.adjoin k {v.value^2}).toSubfield :=
  (project_invariant v).moduli k

theorem project_form (v : Vertex) :
    HasForm k (project (diagram v)) ↔ v.value^2 ∈ k :=
  (TerminalQuartic.fixed_descent k _).trans ((project_invariant v).fixed k)

theorem project_count (X : Classes H) : count k (project X) = count k X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  by_cases h : IsAlgebraic k v.value
  · rw [((project_invariant v).algebraic k).mpr (h.pow 2),(count_zero_iff k v).mpr h]
  have ht : Transcendental k (v.value^2) := fun ha ↦ h (.of_pow (by decide : 0 < 2) ha)
  rw [((project_invariant v).transcendental k).mpr ht,(count_one_iff k v).mpr h]

theorem lift_criterion (v : Vertex) :
    (∃ X, project X = project (diagram v) ∧ HasForm k X) ↔ v.value ∈ k := by
  refine ⟨?_,fun hv ↦ ⟨_,rfl,(hasForm_iff _ _).mpr hv⟩⟩
  rintro ⟨X,h,hX⟩
  rcases project_fiber.mp h with rfl|rfl
  · exact (hasForm_iff k _).mp hX
  rw [involution_diagram,hasForm_iff] at hX
  rcases v with _|_|_|_|(_|t) <;> simp_all [Vertex.reverse,Vertex.value]

end FiniteHilbert.BinaryPencil
