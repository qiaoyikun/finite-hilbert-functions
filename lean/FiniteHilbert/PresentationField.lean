import FiniteHilbert.IdealToForm

/-!
# The field and rank of an individual presentation ideal

Changing from one word basis to another leaves the generated field
unchanged, even before taking algebraic closure.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H K : HF} {p : Space H} {q : Space K} {k L : Subfield ℂ}

theorem has_word_map (p : Space H) :
    ∃ f, ∃ w, Normalized p (wordValue H ∘ w) f := by
  obtain ⟨_,w,_,_,hn⟩ := word_chart (p := p) rfl
  exact ⟨_,w,hn⟩

def wordMap (p : Space H) := (has_word_map p).choose

theorem stable_coordinates_iff :
    StableOver k p ↔ Set.range (coords (wordMap p)) ⊆ k := by
  obtain ⟨w,hw⟩ := (has_word_map p).choose_spec
  exact hw.stable_iff

def idealField (k : Subfield ℂ) (p : Space H) : Subfield ℂ :=
  (IntermediateField.adjoin k (Set.range (coords (wordMap p)))).toSubfield

def idealRank (k : Subfield ℂ) (p : Space H) : ℕ :=
  trSize k (Set.range (coords (wordMap p)))

theorem idealField_le :
    idealField k p ≤ L ↔ k ≤ L ∧ StableOver L p := by
  rw [stable_coordinates_iff]
  constructor
  · intro h
    refine ⟨fun z hz ↦ h (IntermediateField.algebraMap_mem _ (⟨z,hz⟩ : k)),
      fun z hz ↦ h (IntermediateField.subset_adjoin _ _ hz)⟩
  rintro ⟨hk,hs⟩
  exact IntermediateField.adjoin_le_subfield k _ (by rintro _ ⟨z,rfl⟩; exact hk z.property) hs

theorem stable_idealField (k : Subfield ℂ) (p : Space H) : StableOver (idealField k p) p :=
  (idealField_le.mp le_rfl).2

theorem field_congr (k : Subfield ℂ) (he : ∀ L, StableOver L p ↔ StableOver L q) :
    idealField k p = idealField k q := by
  apply le_antisymm
  · rw [idealField_le,he]
    exact idealField_le.mp le_rfl
  rw [idealField_le,← he]
  exact idealField_le.mp le_rfl

theorem rank_congr (k : Subfield ℂ) (he : ∀ L, StableOver L p ↔ StableOver L q) :
    idealRank k p = idealRank k q := by
  apply le_antisymm
  · apply trSize_le_of_subset k (Set.finite_range _)
    rw [← stable_coordinates_iff,he,stable_coordinates_iff]
    exact subset_fieldOf k _
  apply trSize_le_of_subset k (Set.finite_range _)
  rw [← stable_coordinates_iff,← he,stable_coordinates_iff]
  exact subset_fieldOf k _

variable {f : QuotMap H} {w : QuotIndex H → Word H}

theorem Normalized.ideal_field (hf : Normalized p (wordValue H ∘ w) f) (k : Subfield ℂ) :
    idealField k p = (IntermediateField.adjoin k (Set.range (coords f))).toSubfield := by
  refine le_antisymm (idealField_le.mpr ⟨?_,hf.stable_iff.mpr
    (IntermediateField.subset_adjoin _ _)⟩) ?_
  · exact fun z hz ↦ IntermediateField.algebraMap_mem _ (⟨z,hz⟩ : k)
  exact IntermediateField.adjoin_le_subfield k _
    (by rintro _ ⟨z,rfl⟩; exact (idealField_le.mp le_rfl).1 z.property)
    (hf.stable_iff.mp (stable_idealField k p))

theorem Normalized.ideal_rank (hf : Normalized p (wordValue H ∘ w) f) (k : Subfield ℂ) :
    idealRank k p = trSize k (Set.range (coords f)) := by
  apply le_antisymm
  · apply trSize_le_of_subset k (Set.finite_range _)
    rw [← stable_coordinates_iff,hf.stable_iff]
    exact subset_fieldOf k _
  apply trSize_le_of_subset k (Set.finite_range _)
  rw [← hf.stable_iff,stable_coordinates_iff]
  exact subset_fieldOf k _

end FiniteHilbert.Presentation
