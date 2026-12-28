import FiniteHilbert.GenericClasses
import FiniteHilbert.OpenConjugacy

/-!
# Class counts and conjugacy counts locally on the largest orbits
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {d m : ℕ} {U : Set (Classes H)}
    (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (k : Subfield ℂ) (hu : IsOpen U) (hn : U.Nonempty)

theorem top_constructible (H : HF) : Constructible (topLevel H) :=
  constructible_locallyClosed (topLevel_open _).isLocallyClosed

include hi hu hn in
theorem meets_top : (topLevel H ∩ U).Nonempty := by
  rw [Set.inter_comm]
  exact (topLevel_dense hi).inter_open_nonempty U hu hn

include hi hd hu hn

theorem local_parameters (m : ℕ) :
    (∃ a ∈ topLevel H ∩ U, count k a = m) ↔
      m ≤ d - maxFiber H ∧ Available k m := by
  rw [(fixed_top k).open_spectrum (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn),topLevel_full hi,hd,natDim_le_natDim]
  have := maxFiber_bound ⟨hi.1.choose⟩ hd
  exact and_congr_left' (by omega)

theorem local_positive (hm : 0 < m) :
    Nonempty (↥{a ∈ topLevel H ∩ U | count k a = m} ≃ ℂ) ↔
      m ≤ d - maxFiber H ∧ Available k m := by
  rw [(fixed_top k).open_positive (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) hm,topLevel_full hi,hd,natDim_le_natDim]
  have := maxFiber_bound ⟨hi.1.choose⟩ hd
  exact and_congr_left' (by omega)

theorem local_zero (hp : maxFiber H < d) :
    Nonempty (↥{a ∈ topLevel H ∩ U | count k a = 0} ≃ k) := by
  refine (fixed_top k).open_zero (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) ?_
  rw [topLevel_full hi,hd,natDim_le_natDim]
  exact hp

theorem local_below (hm : m < d - maxFiber H) (ha : Available k m) :
    Nonempty (familyOrbits k (topLevel H ∩ U) m ≃ k) := by
  refine (fixed_top k).open_below (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) ?_ ha
  rw [topLevel_full hi,hd,natDim_le_natDim]
  omega

theorem local_last (ha : Available k (d - maxFiber H)) :
    ∃ a ∈ topLevel H ∩ U, Dense (classOrbit k a) ∧
      familyOrbits k (topLevel H ∩ U) (d - maxFiber H) = {classOrbit k a} := by
  have he : familyDimension (topLevel H) = natDim (maxFiber H + (d - maxFiber H)) := by
    rw [topLevel_full hi,hd,Nat.add_sub_of_le (maxFiber_bound ⟨hi.1.choose⟩ hd)]
  obtain ⟨a,hx,hm,ho⟩ := (fixed_top k).open_last (top_constructible _) (irreducible_top hi)
    Set.Subset.rfl hu (meets_top hi hu hn) he ha
  exact ⟨a,hx,(dense_top hi hd k a).mpr ⟨hx.1,hm⟩,ho⟩

end FiniteHilbert.Parameters
