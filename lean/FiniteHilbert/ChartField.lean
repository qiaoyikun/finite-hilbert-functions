import FiniteHilbert.MarkedArithmetic
import FiniteHilbert.LongScalarForm
import FiniteHilbert.FormBaseChange

/-! The normalized vector generates the field of moduli of the
corresponding long scalar class, for every eligible mark. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Marked
open scoped Classical
open LongScalar Parameters Descent

variable {d n e r : ℕ} {v u : Vec d} {i j : Fin d}
variable {H : HF} (D : Diagram H d) (he : n+2 < e) (hn : n < d)
variable {k L : Subfield ℂ}

theorem chart_fixed (hi : Eligible n v i) (σ : ℂ ≃+* ℂ) :
    twistOrder σ _ (chart he v i) = chart he v i ↔ σ ∘ vector v i = vector v i := by
  have hσ : Eligible n (σ ∘ v) i := by rwa [Eligible,mult_map]
  rw [chart_twist,chart_eq he hσ hi,vector_map]

theorem chart_entries (hi : Eligible n v i) (k : Subfield ℂ) :
    Set.range (vector v i) ⊆ (moduliField k (chart he v i) : Set ℂ) := by
  rintro _ ⟨j,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  exact congrFun ((chart_fixed he hi σ).mp (fixes_moduliField.mp hσ).2) j

theorem chart_moduli (hi : Eligible n v i) (k : Subfield ℂ) :
    moduliField k (chart he v i) =
      (IntermediateField.adjoin k (Set.range (vector v i))).toSubfield := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_subfield k _ ?_ (chart_entries he hi k))
  · intro z hz
    apply fixed_iff_mem.mp
    intro σ hσ
    obtain ⟨hk,hv⟩ := fixes_adjoin_iff.mp hσ
    apply mem_moduliField.mp hz σ ⟨hk,by simp⟩
    exact (chart_fixed he hi σ).mpr (funext fun j ↦ hv _ (Set.mem_range_self j))
  rintro _ ⟨x,rfl⟩
  exact base_le_moduliField _ _ x.property

theorem chart_form (hi : Eligible n v i) (L : Subfield ℂ) :
    HasForm L (chart he v i) ↔ Set.range (vector v i) ⊆ (L : Set ℂ) := by
  constructor
  · exact fun h ↦ (chart_entries he hi L).trans (moduliField_le_of_form le_rfl h)
  intro h
  apply (LongScalar.descends (lower n) he L (chart he v i)).mono
  rw [chart_moduli he hi]
  exact IntermediateField.adjoin_le_subfield L _ (by rintro _ ⟨x,rfl⟩; exact x.property) h

theorem chart_models (hd : 2 ≤ d) (hi : Eligible n v i) (h : HasForm L (chart he v i)) :
    HasForm L ((relationDiagram hd).map v) ∧ HasForm L ((outputDiagram hd).map v) :=
  Marked.models hd v i L ((chart_form he hi L).mp h)

end FiniteHilbert.BinaryForms.Marked
