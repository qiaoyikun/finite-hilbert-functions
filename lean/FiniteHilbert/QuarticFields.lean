import FiniteHilbert.QuarticConjugates
import FiniteHilbert.ScalarInvariant

/-!
# No obstruction to descent for a terminal binary quartic

Use the same table over every subfield containing the parameter.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.TerminalQuartic

variable (k : Subfield ℂ) (v : Vertex)

theorem invariant : ScalarInvariant (diagram v) v.value := fun σ ↦ fixed_iff σ v

theorem value_mem : v.value ∈ moduliField k (diagram v) :=
  (invariant v).mem k

theorem fixed_value :
    (∀ σ, Fixes k ∅ σ → twistOrder σ H (diagram v) = diagram v) ↔ v.value ∈ k :=
  (invariant v).fixed k

theorem table_over (hv : v.value ∈ k) : Set.range v.table ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have h := Vertex.move_table σ v
  rw [(v.move_eq σ).mpr (hσ.1 _ hv)] at h
  exact congrFun h.symm i

theorem hasForm_iff : HasForm k (diagram v) ↔ v.value ∈ k := by
  constructor
  · exact fun h ↦ (moduliField_le_of_form le_rfl h) (value_mem k v)
  exact fun hv ↦ form_of_table (encodes_iff_tables.mp v.represents) (table_over k v hv)

theorem field_of_moduli :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  (invariant v).moduli k

theorem descends (a : Classes H) : HasForm (moduliField k a) a := by
  obtain ⟨w,rfl⟩ := diagram.surjective a
  exact (hasForm_iff _ w).mpr (value_mem k w)

theorem fixed_descent (a : Classes H) :
    HasForm k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a := by
  obtain ⟨w,rfl⟩ := diagram.surjective a
  exact (hasForm_iff k w).trans (fixed_value k w).symm

theorem class_field : classField k (diagram v) = fieldOf k {v.value} :=
  (invariant v).field k

theorem scalar_count : count k (diagram v) = trSize k {v.value} :=
  (invariant v).rank k

theorem count_zero_iff : count k (diagram v) = 0 ↔ IsAlgebraic k v.value :=
  (invariant v).algebraic k

theorem count_one_iff : count k (diagram v) = 1 ↔ Transcendental k v.value :=
  (invariant v).transcendental k

end FiniteHilbert.TerminalQuartic
