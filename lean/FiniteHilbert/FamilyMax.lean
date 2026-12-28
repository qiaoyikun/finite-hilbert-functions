import FiniteHilbert.FamilyDimensions
import HilbertModality.Union

/-! Attainment of the dimension of a finite union by one of its orbits. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {S : Set (Classes H)} {x : Classes H}

theorem familyDimension_univ (H : HF) :
    familyDimension (Set.univ : Set (Classes H)) = idealDim H (Y H) := by
  have h : Set.range (Space.J (H := H)) = Y H := by
    ext J
    exact ⟨by rintro ⟨K,rfl⟩; exact K.mem,fun hj ↦ ⟨⟨J,hj⟩,rfl⟩⟩
  rw [familyDimension,Set.preimage_univ,Set.image_univ,h]

theorem family_at_max (hs : S.Finite) (hx : x ∈ S)
    (hm : ∀ y ∈ S, fiberDimension y ≤ fiberDimension x) :
    lawDim (laws S) = natDim (orbitDimension x) ∧
      familyDimension S = natDim (fiberDimension x) := by
  have hl : lawDim (laws S) = natDim (orbitDimension x) := by
    apply le_antisymm
    · have h : ∀ U ∈ orbit '' S, lawDim U ≤ natDim (orbitDimension x) := by
        rintro _ ⟨y,hy,rfl⟩
        rw [orbitDimension_spec,orbit_shift,orbit_shift,natDim_le_natDim]
        exact Nat.add_le_add_right (hm y hy) _
      have hb := lawDim_biUnion_le (hs.image orbit) (f := id) h
      rw [Set.biUnion_image] at hb
      exact hb
    rw [← orbitDimension_spec]
    exact lawDim_mono (Set.subset_biUnion_of_mem (u := orbit) hx)
  refine ⟨hl,add_natDim_injective (offset H) ?_⟩
  rw [family_shift,orbit_shift,natDim_add] at hl
  exact hl

theorem family_max (hs : S.Finite) (hn : S.Nonempty) :
    ∃ x ∈ S, lawDim (laws S) = natDim (orbitDimension x) ∧
      familyDimension S = natDim (fiberDimension x) := by
  obtain ⟨x,hx,hm⟩ := S.exists_max_image fiberDimension hs hn
  exact ⟨x,hx,family_at_max hs hx hm⟩

theorem family_full_iff :
    lawDim (laws S) = lawDim (X H) ↔ familyDimension S = idealDim H (Y H) := by
  rw [← laws_univ,← familyDimension_univ,family_shift,family_shift]
  exact (add_natDim_injective (offset H)).eq_iff

theorem family_full_of_unique [Finite (Classes H)]
    (hu : ∀ y, y ≠ x → fiberDimension y < fiberDimension x) :
    lawDim (laws S) = lawDim (X H) ↔ x ∈ S := by
  have hm (T : Set (Classes H)) (hx : x ∈ T) :
      lawDim (laws T) = natDim (orbitDimension x) := by
    refine (family_at_max T.toFinite hx (fun y _ ↦ ?_)).1
    by_cases h : y = x
    · rw [h]
    exact (hu y h).le
  rw [← laws_univ,hm _ (Set.mem_univ x)]
  refine ⟨fun h ↦ ?_,hm S⟩
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [laws,lawDim,natDim] at h
  obtain ⟨y,hy,hl,_⟩ := family_max S.toFinite hne
  have he := natDim_injective (hl.symm.trans h)
  rw [orbit_shift,orbit_shift] at he
  by_contra hn
  exact (hu y (fun e ↦ hn (e ▸ hy))).ne (Nat.add_right_cancel he)

end FiniteHilbert.Presentation
