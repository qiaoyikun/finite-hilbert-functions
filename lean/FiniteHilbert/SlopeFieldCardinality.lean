import FiniteHilbert.FourthParameterLine
import FiniteHilbert.RationalSlopeDegrees
import FiniteHilbert.FieldCardinality

/-! Count classes in every nonempty field and degree stratum, with the outgoing Hasse edge. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

theorem field_cardinality (h : CubicField E) : Nonempty (classesFor E ≃ k) := by
  obtain ⟨f,hf,hg⟩ := field_line h
  refine card_of_parameters (generic ∘ f) (fun x ↦ ⟨_,hf x,rfl⟩) (fun a ↦ ?_)
    (fun _ hx ↦ models_algebraic k _ (class_form hx))
  rcases Set.eq_empty_or_nonempty ((generic ∘ f) ⁻¹' {a}) with he|⟨x,hx⟩
  · rw [he]; exact Set.finite_empty
  exact (hg (f x)).subset fun _ hy ↦
    generic_injective ((show generic _ = a from hy).trans (Eq.symm hx))

theorem degree_cardinality {n : ℕ} (h : (degreeClasses k n).Nonempty) :
    Nonempty (degreeClasses k n ≃ k) := by
  obtain ⟨_,t,⟨ht,rfl⟩,rfl⟩ := h
  obtain ⟨e⟩ := field_cardinality (cubic_field_iff.mpr (slope_triple ht))
  have hs : classesFor (slopeField k t) ⊆ degreeClasses k (degree k t) := by
    rintro _ ⟨s,⟨hr,he⟩,rfl⟩
    exact ⟨s,⟨hr,by rw [degree,degree,he]⟩,rfl⟩
  let f : k → Classes [1,4,2] := fun z ↦ (e.symm z).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  refine card_of_parameters f (fun z ↦ hs (e.symm z).property)
    (fun a ↦ (Set.finite_singleton a).preimage hi.injOn) ?_
  rintro _ ⟨s,⟨hr,_⟩,rfl⟩
  exact models_algebraic k _ ((moving_form k s).mpr hr)

theorem field_arrow {a b : Classes [1,4,2]} (h : a ∈ classesFor E) :
    Arrow a b ↔ b = discrete 1 := by
  obtain ⟨t,_,rfl⟩ := h
  exact generic_arrow

end FiniteHilbert.Segre.Four.Chart
