import FiniteHilbert.OrbitDimension
import FiniteHilbert.FamilyDimensions

/-!
# Reading modality directly from the unmarked classes

The comparison between presentations and laws is the companion
project's presentationThresholds theorem.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF}

theorem fiber_image (a : Space H) :
    Space.J '' fiber (classOf a) = idealOrbit H a.J := by
  ext I
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (mem_fiber_iff b a).mp hb
  intro hI
  exact ⟨⟨I,idealOrbit_subset_Y a.mem hI⟩,(mem_fiber_iff _ a).mpr hI,rfl⟩

def levelSet (H : HF) (j : ℕ) : Set (Classes H) := {a | fiberDimension a = j}

theorem level_image (H : HF) (j : ℕ) :
    Space.J '' (classOf ⁻¹' levelSet H j) = Ystratum H j := by
  have he (a : Space H) :
      a ∈ classOf ⁻¹' levelSet H j ↔ idealDim H (idealOrbit H a.J) = natDim j := by
    change fiberDimension (classOf a) = j ↔ _
    rw [← fiber_image,fiberDimension_spec,natDim_injective.eq_iff]
  ext I
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.mem,(he a).mp ha⟩
  rintro ⟨hI,hj⟩
  exact ⟨⟨I,hI⟩,(he _).mpr hj,rfl⟩

theorem modality_levels (H : HF) (r : ℕ) :
    ModalityAtLeast H r ↔ ∃ j, (levelSet H j).Nonempty ∧
      natDim (j+r) ≤ familyDimension (levelSet H j) := by
  rw [presentationThresholds,PresentationAtLeast]
  refine exists_congr fun j ↦ ?_
  rw [← level_image,Set.image_nonempty,familyDimension]
  apply and_congr_left'
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨classOf a,ha⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := classOf_surjective H x
  exact ⟨a,hx⟩


theorem family_singleton (a : Classes H) :
    familyDimension {a} = natDim (fiberDimension a) :=
  fiberDimension_spec a

variable {K : HF} (e : Classes H ≃ Classes K)
  (he : ∀ S, familyDimension (e '' S) = familyDimension S)

include he

theorem fiber_of_families (a : Classes H) : fiberDimension (e a) = fiberDimension a := by
  have h := he {a}
  rw [Set.image_singleton,family_singleton,family_singleton] at h
  exact natDim_injective h

theorem level_of_families (j : ℕ) : e '' levelSet H j = levelSet K j := by
  ext y
  obtain ⟨a,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change fiberDimension a = j ↔ fiberDimension (e a) = j
  rw [fiber_of_families e he]

theorem modality_of_families (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast K r := by
  rw [modality_levels,modality_levels]
  refine exists_congr fun j ↦ ?_
  rw [← level_of_families e he,Set.image_nonempty,he]

end FiniteHilbert.Presentation
