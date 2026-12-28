import FiniteHilbert.PlaneConjugation

/-! Fields of definition and exact parameter counts on both cubic diagrams. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Parameters Descent

variable (k : Subfield ℂ) (v : Vertex)

theorem invariant : ScalarInvariant (diagram v) v.value := by
  intro σ
  rw [twist_class,diagram.injective.eq_iff,conjugate_iff]

theorem output_invariant : ScalarInvariant (dualDiagram v) v.value := by
  intro σ
  rw [twist_output,dualDiagram.injective.eq_iff,conjugate_iff]

theorem hasForm_iff : HasForm k (diagram v) ↔ v.value ∈ k := by
  refine ⟨fun h ↦ moduliField_le_of_form le_rfl h ((invariant v).mem k),fun hv ↦ ?_⟩
  apply relShape.form_of_generator v.ne_zero
  intro σ hσ
  rw [relation_conjugate,(conjugate_iff σ v).mpr (hσ.1 _ hv)]

theorem output_form : HasForm k (dualDiagram v) ↔ v.value ∈ k :=
  (polarPair.dual_form_iff k (diagram v)).trans (hasForm_iff k v)

theorem field_of_moduli :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield ∧
    moduliField k (dualDiagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  ⟨(invariant v).moduli k,(output_invariant v).moduli k⟩

theorem definition_fields :
    HasForm (moduliField k (diagram v)) (diagram v) ∧
    HasForm (moduliField k (dualDiagram v)) (dualDiagram v) :=
  ⟨(hasForm_iff _ v).mpr ((invariant v).mem k),
    (output_form _ v).mpr ((output_invariant v).mem k)⟩

theorem integral :
    (HasForm ℤ (diagram v) ↔ ∃ t : ℚ, v.value = t) ∧
    (HasForm ℤ (dualDiagram v) ↔ ∃ t : ℚ, v.value = t) := by
  rw [integral_iff_rational,integral_iff_rational,rational_iff_primeField,
    rational_iff_primeField,hasForm_iff,output_form,and_self]
  exact exists_congr fun _ ↦ eq_comm

theorem one_parameter :
    (count k (diagram v) = 1 ↔ Transcendental k v.value) ∧
    (count k (dualDiagram v) = 1 ↔ Transcendental k v.value) :=
  ⟨(invariant v).transcendental k,(output_invariant v).transcendental k⟩

theorem zero_parameters :
    (count k (diagram v) = 0 ↔ IsAlgebraic k v.value) ∧
    (count k (dualDiagram v) = 0 ↔ IsAlgebraic k v.value) :=
  ⟨(invariant v).algebraic k,(output_invariant v).algebraic k⟩

theorem singular_integral (hs : ¬ Smooth v.form) :
    HasForm ℤ (diagram v) ∧ HasForm ℤ (dualDiagram v) := by
  rw [(integral v).1,(integral v).2,and_self]
  cases v with
  | regular t =>
    have he : t = nodal := by
      by_contra hn
      exact hs (regular_smooth hn)
    exact ⟨-27/4,by norm_num [he,nodal,Vertex.value]⟩
  | _ => exact ⟨0,(Rat.cast_zero).symm⟩

open BinaryForms (subdiagram)

theorem models_elementary :
    (subdiagram {a : Classes relH | HasForm k a}).IsElementary ∧
    (subdiagram {a : Classes outH | HasForm k a}).IsElementary := by
  rw [relShape.models_elementary (by decide),polarPair.right.models_elementary (by decide)]
  change (Shape.regular relH)ᶜ ⊆ {a | HasForm k a} ∧
    (Shape.regular outH)ᶜ ⊆ {a | HasForm k a}
  rw [relationsPanel.eight,outputsPanel.eight]
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact (singular_integral v ((mem_singularSet v).mp hv)).1.extend k
  rintro _ ⟨v,hv,rfl⟩
  exact (singular_integral v ((mem_singularSet v).mp hv)).2.extend k

end FiniteHilbert.TernaryCubic
