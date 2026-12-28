import FiniteHilbert.RelationConjugate

/-!
# Descent of a single quartic relation

The two representatives in a fixed frame use the same normal
coordinates. There is no obstruction at the field of moduli.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Moduli FiniteHilbert.Descent
namespace FiniteHilbert.TerminalQuartic.Relation

variable (k : Subfield ℂ)

theorem dual_twist (σ : ℂ ≃+* ℂ) (a : Classes H) :
    pair.dual (twistOrder σ H a) = twistOrder σ K (pair.dual a) := by
  obtain ⟨v,rfl⟩ := TerminalQuartic.diagram.surjective a
  rw [TerminalQuartic.twist_diagram]
  exact (twist_diagram σ v).symm

theorem moduli_eq (a : Classes H) :
    moduliField k (pair.dual a) = moduliField k a :=
  moduliField_of_injective pair.dualEquiv.injective (fun σ _ ↦ dual_twist σ) a

theorem field_of_moduli (v : Vertex) :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  (moduli_eq k _).trans (TerminalQuartic.field_of_moduli k v)

theorem value_mem (v : Vertex) : v.value ∈ moduliField k (diagram v) :=
  mem_moduliField.mpr fun σ _ h ↦ (fixed_iff σ v).mp h

theorem table_over (v : Vertex) (hv : v.value ∈ k) : Set.range (table v) ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have he := move_table σ v
  rw [(v.move_eq σ).mpr (hσ.1 _ hv)] at he
  exact congrFun he.symm i

theorem hasForm_iff (v : Vertex) : HasForm k (diagram v) ↔ v.value ∈ k :=
  ⟨fun h ↦ (moduliField_le_of_form le_rfl h) (value_mem k v),
    fun hv ↦ form_of_table (encodes_iff_tables.mp (represents v)) (table_over k v hv)⟩

theorem descends (b : Classes K) : HasForm (moduliField k b) b := by
  obtain ⟨v,rfl⟩ := diagram.surjective b
  exact (hasForm_iff _ v).mpr (value_mem k v)

theorem form_iff (a : Classes H) : HasForm k (pair.dual a) ↔ HasForm k a := by
  obtain ⟨v,rfl⟩ := TerminalQuartic.diagram.surjective a
  exact (hasForm_iff k v).trans (TerminalQuartic.hasForm_iff k v).symm

theorem count_eq (a : Classes H) : count k (pair.dual a) = count k a :=
  count_eq_of_field (by rw [classField_moduliField,classField_moduliField,moduli_eq])

end FiniteHilbert.TerminalQuartic.Relation
