import FiniteHilbert.ClassCode
import FiniteHilbert.ConjugateDegree

/-!
# Field of moduli of an unmarked local algebra

The finite polynomial invariant generates exactly the fixed field of
the stabilizer. This characterization removes all choices of planes
and orderings from the resulting field.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}
variable {k L : Subfield ℂ} {σ : ℂ ≃+* ℂ} {z : ℂ}

def moduliField (k : Subfield ℂ) (a : Classes H) :=
  (IntermediateField.adjoin k (Set.range (code a))).toSubfield

theorem base_le_moduliField (k : Subfield ℂ) (a : Classes H) : k ≤ moduliField k a :=
  IntermediateField.adjoin_contains_field_as_subfield _ k

theorem code_mem (k : Subfield ℂ) (a : Classes H) : Set.range (code a) ⊆ moduliField k a :=
  IntermediateField.subset_adjoin k _

theorem fixes_moduliField :
    Fixes (moduliField k a) ∅ σ ↔ Fixes k ∅ σ ∧ twistOrder σ H a = a := by
  rw [moduliField,fixes_adjoin_iff,code_fixed]
  exact ⟨fun h ↦ ⟨h.mono (Set.empty_subset _),h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem mem_moduliField :
    z ∈ moduliField k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → σ z = z := by
  rw [← fixed_iff_mem]
  simp_rw [fixes_moduliField,and_imp]

theorem moduliField_le_of_form (hk : k ≤ L) (hf : Descent.HasForm L a) :
    moduliField k a ≤ L := by
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  exact mem_moduliField.mp hz σ ⟨fun z hz ↦ hσ.1 _ (hk hz),hσ.2⟩ (hσ.class_of_form hf)

theorem moduliField_le_classField (k : Subfield ℂ) (a : Classes H) :
    moduliField k a ≤ classField k a :=
  le_sInf fun _ h ↦ moduliField_le_of_form h.1 h.2.2

variable {G : HF}

theorem moduliField_of_equivariant {f : Classes H → Classes G}
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (a : Classes H) : moduliField k (f a) ≤ moduliField k a := by
  intro z hz
  refine mem_moduliField.mpr fun σ hσ ha ↦ mem_moduliField.mp hz σ hσ ?_
  rw [← h σ hσ,ha]

theorem moduliField_of_injective {f : Classes H → Classes G} (hf : Function.Injective f)
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (a : Classes H) : moduliField k (f a) = moduliField k a := by
  refine le_antisymm (moduliField_of_equivariant h a) fun z hz ↦ ?_
  refine mem_moduliField.mpr fun σ hσ ha ↦ mem_moduliField.mp hz σ hσ (hf ?_)
  rw [h σ hσ,ha]

end FiniteHilbert.Parameters
