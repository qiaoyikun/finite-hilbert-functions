import FiniteHilbert.GenericClasses
import FiniteHilbert.SmallOrbits
import FiniteHilbert.Descent

/-!
# Parameter counts away from the largest orbits

A class with positive parameter count is not closed, and so its
presentation orbit has dimension at least the embedding dimension.
On an irreducible space, dropping below the largest orbits costs
one more dimension. This gives an exact modality criterion.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Descent
namespace FiniteHilbert.Parameters

variable {H : HF} {a : Classes H} {k : Subfield ℂ}

theorem positive_nonclosed (ha : 0 < count k a) : ¬ ClosedOrbit a := by
  intro hc
  exact ha.ne' ((count_zero k a).mpr ((closed_integral ⟨a,hc⟩).extend _))

theorem positive_fiber (ha : 0 < count k a) : embDim H ≤ fiberDimension a := by
  refine (lower_bound a ?_).2 (positive_nonclosed ha)
  intro he
  have hf : Nat.card (Classes H) = 1 := by
    rcases he with rfl|he
    · exact field_card
    exact full_card_of_test he
  exact positive_nonclosed ha ((closedOrbit_iff a).mpr fun b _ ↦
    ((Nat.card_eq_one_iff_unique.mp hf).1.elim a b).le)

variable {d : ℕ} (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)

include hd in
theorem count_plus_fiber (k : Subfield ℂ) (a : Classes H) :
    count k a + fiberDimension a ≤ d := by
  rw [← natDim_le_natDim,← hd,← classOrbit_presentation]
  exact idealDim_mono (Set.image_mono (Set.preimage_mono (Set.subset_univ _)))

include hi hd

theorem strict_off_top (k : Subfield ℂ) (ha : a ∉ topLevel H) :
    count k a + fiberDimension a < d := by
  refine lt_of_le_of_ne (count_plus_fiber hd k a) fun he ↦ ?_
  exact ha (dense_mem_top k a ((dense_count hi hd k a).mpr he))

theorem count_off_top (k : Subfield ℂ) (ha : a ∉ topLevel H) :
    count k a ≤ d - (embDim H + 1) := by
  by_cases hp : 0 < count k a
  · have := positive_fiber hp
    have := strict_off_top hi hd k ha
    omega
  omega

theorem count_bound (k : Subfield ℂ) (a : Classes H) :
    count k a ≤ d - min (maxFiber H) (embDim H + 1) := by
  by_cases ha : a ∈ topLevel H
  · have h := count_plus_fiber hd k a
    rw [show fiberDimension a = maxFiber H from ha] at h
    omega
  have := count_off_top hi hd k ha
  omega

theorem exact_of_small_peak (hp : maxFiber H ≤ embDim H + 1) :
    ModalityExactly H (d - maxFiber H) := by
  exact small_orbit_exact hi hd hp

end FiniteHilbert.Parameters
