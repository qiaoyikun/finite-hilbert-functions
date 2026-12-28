import FiniteHilbert.FiberThresholds

/-!
# A level of full presentation dimension in any nonempty family
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {S : Set (Classes H)}

theorem finite_levels (H : HF) : (Set.range (fiberDimension (H := H))).Finite := by
  refine ((Moduli.dimensions_finite H).image (· - offset H)).subset ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨_,Set.mem_range_self a,by simp only [orbit_shift,Nat.add_sub_cancel]⟩

theorem full_level (hs : S.Nonempty) :
    ∃ a ∈ S, familyDimension (S ∩ levelSet H (fiberDimension a)) = familyDimension S := by
  let D := fiberDimension '' S
  letI : Finite D := ((finite_levels H).subset (Set.image_subset_range _ _)).to_subtype
  let f (j : ↥D) := lawCoordinates '' laws (S ∩ levelSet H j.val)
  have hc (x) (hx : x ∈ lawCoordinates '' laws S) : ∃ j, x ∈ f j := by
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨⟨_,Set.mem_image_of_mem fiberDimension ha⟩,z,
      Set.mem_iUnion₂.mpr ⟨a,⟨ha,rfl⟩,ho⟩,rfl⟩
  obtain ⟨⟨_,a,ha,rfl⟩,he⟩ := Fibers.max_cover ((Moduli.laws_nonempty hs).image _) f hc
  refine ⟨a,ha,add_natDim_injective (offset H) ?_⟩
  dsimp only
  rw [← family_shift,← family_shift]
  exact le_antisymm (lawDim_mono (Moduli.laws_mono Set.inter_subset_left)) he

theorem modality_of_family (hs : S.Nonempty) {m : ℕ}
    (h : ∀ a ∈ S, natDim (fiberDimension a + m) ≤ familyDimension S) :
    ModalityAtLeast H m := by
  obtain ⟨a,ha,he⟩ := full_level hs
  refine (modality_levels H m).mpr ⟨_,⟨a,rfl⟩,?_⟩
  refine (h a ha).trans (he.ge.trans ?_)
  exact idealDim_mono (Set.image_mono (Set.preimage_mono Set.inter_subset_right))

end FiniteHilbert.Presentation
