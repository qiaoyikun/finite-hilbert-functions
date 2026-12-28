import FiniteHilbert.FormBaseChange
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Degrees of finite fields of definition over a specified base. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Descent

variable {H : HF} {a : Classes H} {L : Subfield ℂ} {n : ℕ}

def formDegrees (L : Subfield ℂ) (a : Classes H) : Set ℕ :=
  {n | ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Module.finrank L E = n ∧ HasForm E a}

private theorem positive {K E : Type} [Field K] [Field E] [Algebra K E]
    (h : FiniteDimensional K E) : 0 < Module.finrank K E :=
  Module.finrank_pos

theorem formDegrees_pos (hn : n ∈ formDegrees L a) : 0 < n := by
  obtain ⟨E,hE,he,_⟩ := hn
  exact lt_of_lt_of_eq (positive (K := L) (E := E) hE) he

theorem bot_form (L : Subfield ℂ) (a : Classes H) :
    HasForm (⊥ : IntermediateField L ℂ) a ↔ HasForm L a := by
  change HasForm (⊥ : IntermediateField L ℂ).toSubfield a ↔ _
  rw [IntermediateField.bot_toSubfield]
  exact (fieldRange_iff L).symm

theorem one_mem_formDegrees : 1 ∈ formDegrees L a ↔ HasForm L a := by
  constructor
  · rintro ⟨E,_,he,h⟩
    rw [IntermediateField.finrank_eq_one_iff] at he
    subst E
    exact (bot_form L a).mp h
  exact fun h ↦ ⟨⊥,inferInstance,IntermediateField.finrank_bot,(bot_form L a).mpr h⟩

theorem HasForm.least (h : HasForm L a) : IsLeast (formDegrees L a) 1 :=
  ⟨one_mem_formDegrees.mpr h,fun _ hn ↦ formDegrees_pos hn⟩

theorem least_two (h : ¬ HasForm L a) (hn : n ∈ formDegrees L a) (hle : n ≤ 2) :
    IsLeast (formDegrees L a) 2 := by
  have h' : ∀ m ∈ formDegrees L a, 2 ≤ m := by
    intro m hm
    have hp := formDegrees_pos hm
    have hne : m ≠ 1 := fun he ↦ h (one_mem_formDegrees.mp (he ▸ hm))
    omega
  exact ⟨(le_antisymm hle (h' n hn)) ▸ hn,fun m ↦ h' m⟩

end FiniteHilbert.Descent
