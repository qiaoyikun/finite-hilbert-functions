import FiniteHilbert.SlopeFieldCardinality
import FiniteHilbert.PolarDescent

/-! Transport every field stratum, cardinality, descent and outgoing edge to the polar diagram. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

open SingularPencil.FourVariables (polar polar_pair)

def polarClassesFor (E : IntermediateField k ℂ) := polar '' classesFor E

theorem polar_occurs : (polarClassesFor E).Nonempty ↔ CubicField E := by
  rw [polarClassesFor,Set.image_nonempty,cubic_occurs]

theorem polar_cardinality (h : CubicField E) : Nonempty (polarClassesFor E ≃ k) := by
  obtain ⟨e⟩ := field_cardinality h
  exact ⟨(Equiv.Set.image polar _ polar.injective).symm.trans e⟩

theorem polar_degree_cardinality {n : ℕ} (h : (degreeClasses k n).Nonempty) :
    Nonempty (↥(polar '' degreeClasses k n) ≃ k) := by
  obtain ⟨e⟩ := degree_cardinality h
  exact ⟨(Equiv.Set.image polar _ polar.injective).symm.trans e⟩

theorem polar_class {a : Classes [1,4,8]} (h : a ∈ polarClassesFor E) :
    Descent.HasForm k a ∧ ∀ b, Arrow a b ↔ b = polar (discrete 1) := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨((polar_pair x).form_iff k).mp (class_form hx),fun b ↦ ?_⟩
  obtain ⟨y,rfl⟩ := polar.surjective b
  rw [polar.injective.eq_iff]
  exact (apply_covBy_apply_iff SingularPencil.FourVariables.polar).trans (field_arrow hx)

end FiniteHilbert.Segre.Four.Chart
