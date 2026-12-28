import FiniteHilbert.CubicFieldCriterion

/-! A whole line with finite fibres inside each nonempty splitting-field stratum. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

theorem fourth_line (hA : Function.Injective A) (hs : StableScalars k (Set.range A)) :
    ∃ f : k → Parameter, (∀ x, f x ∈ parametersFor (adjoin k (Set.range A))) ∧
      ∀ t, (f ⁻¹' {t}).Finite := by
  obtain ⟨t₀,h₀⟩ := (infinite_fourth hA hs).nonempty
  have hh (x : k) : ∃ t ∈ parametersFor (adjoin k (Set.range A)),
      (x : ℂ) ∈ exceptional A ∨ Gives (fourth A x) t := by
    by_cases he : (x : ℂ) ∈ exceptional A
    · exact ⟨t₀,h₀,.inl he⟩
    obtain ⟨t,ht⟩ := gives_some (fourth_injective hA (fun h ↦ he (.inl h)))
    exact ⟨t,fourth_recovery hA hs x.property he ht,.inr ht⟩
  choose f hf hg using hh
  refine ⟨f,hf,fun t ↦ ?_⟩
  have hinj : Function.Injective (fun x : k ↦ (x : ℂ)) := Subtype.val_injective
  apply (((exceptional_finite hA).union (fourth_finite hA t)).preimage hinj.injOn).subset
  intro x hx
  change f x = t at hx
  subst t
  exact hg x

theorem field_line (h : CubicField E) :
    ∃ f : k → Parameter, (∀ x, f x ∈ parametersFor E) ∧ ∀ t, (f ⁻¹' {t}).Finite := by
  obtain ⟨S,hs,hc,rfl⟩ := cubic_field_iff.mp h
  obtain ⟨A,hA,rfl⟩ := ordered_triple hc
  exact fourth_line hA hs

end FiniteHilbert.Segre.Four.Chart
