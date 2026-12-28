import FiniteHilbert.SignedConjugation
import FiniteHilbert.ScalarInvariant

/-!
# Scalar descent, field of moduli and parameter count for a cubic pencil
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Parameters Moduli

open Descent
variable (k : Subfield ℂ)

theorem invariant (v : Vertex) : ScalarInvariant (diagram v) v.value := fun σ ↦ fixed_iff σ v

theorem field_of_moduli (v : Vertex) :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.value}).toSubfield :=
  (invariant v).moduli k

theorem table_over (v : Vertex) (hv : v.value ∈ k) : Set.range v.table ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have h := Vertex.move_table σ v
  rw [(v.move_eq σ).mpr (hσ.1 _ hv)] at h
  exact congrFun h.symm i

theorem hasForm_iff (v : Vertex) : HasForm k (diagram v) ↔ v.value ∈ k := by
  constructor
  · exact fun h ↦ (moduliField_le_of_form le_rfl h) ((invariant v).mem k)
  exact fun hv ↦ form_of_table (encodes_iff_tables.mp v.represents) (table_over k v hv)

theorem descends (a : Classes H) : HasForm (moduliField k a) a := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  exact (hasForm_iff _ v).mpr ((invariant v).mem k)

theorem fixed_descent (a : Classes H) :
    HasForm k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  exact (hasForm_iff k v).trans ((invariant v).fixed k).symm

theorem class_field (v : Vertex) : classField k (diagram v) = fieldOf k {v.value} :=
  (invariant v).field k

theorem scalar_count (v : Vertex) : count k (diagram v) = trSize k {v.value} :=
  (invariant v).rank k

theorem count_zero_iff (v : Vertex) : count k (diagram v) = 0 ↔ IsAlgebraic k v.value :=
  (invariant v).algebraic k

theorem count_one_iff (v : Vertex) : count k (diagram v) = 1 ↔ Transcendental k v.value :=
  (invariant v).transcendental k

end FiniteHilbert.BinaryPencil
