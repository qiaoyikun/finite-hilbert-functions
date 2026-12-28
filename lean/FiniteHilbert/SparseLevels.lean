import FiniteHilbert.FiniteLowerLevels
import FiniteHilbert.FullFamilies

/-!
# Allowing an infinite penultimate orbit stratum

When all smaller levels except possibly the penultimate one are
finite, the largest orbits still compute the modality on an
irreducible locus. More generally, finite levels below a cutoff
improve the elementary dimension bound by one.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {b m j : ℕ} (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hb : familyDimension (Set.univ : Set (Classes H)) = natDim b)
    (hf : ∀ i < m, (levelSet H i).Finite)

include hi hb

theorem smaller_level (hj : j ≠ maxFiber H) :
    familyDimension (levelSet H j) < natDim b := by
  rw [← hb]
  refine lt_of_le_of_ne (family_mono (Set.subset_univ _)) fun h ↦ ?_
  have hd : Dense (levelSet H j) := fun x ↦
    (dense_in_iff (Set.subset_univ _) hi).mpr h (Set.mem_univ x)
  obtain ⟨a,ha,hj'⟩ := hd.inter_open_nonempty _ (topLevel_open _)
    (topLevel_nonempty ⟨hi.1.choose⟩)
  exact hj ((show fiberDimension a = j from hj').symm.trans ha)

include hf

theorem sparse_upper : ModalityAtMost H (b - min (maxFiber H) (m+1)) := by
  rw [ModalityAtMost,modality_levels]
  rintro ⟨j,hn,hj⟩
  by_cases hs : j < m
  · obtain ⟨a,ha,_,he⟩ := family_max (hf j hs) hn
    rw [he,show fiberDimension a = j from ha,natDim_le_natDim] at hj
    omega
  by_cases he : j = maxFiber H
  · have ht := hj.trans ((family_mono (Set.subset_univ _)).trans_eq hb)
    rw [natDim_le_natDim] at ht
    omega
  have ht := (hj.trans_lt (smaller_level hi hb he)).not_ge
  rw [natDim_le_natDim] at ht
  omega

theorem sparse_exact (hp : maxFiber H ≤ m + 1) :
    ModalityExactly H (b - maxFiber H) := by
  refine ⟨defect_bound ⟨hi.1.choose⟩ hb,?_⟩
  simpa only [min_eq_left hp] using sparse_upper hi hb hf

end FiniteHilbert.Presentation
