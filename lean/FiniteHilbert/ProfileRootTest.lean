import FiniteHilbert.ProfileSupport

/-! Test the profiles only on the roots of the first record. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical
variable {K : Type*} {L M : Blocks K} {t : K} {n j : ℕ}

theorem roots_subset (h : valid M) (hs : size L = size M) (hL : valid L)
    (he : ∀ t ∈ rootsOf L, total L t = total M t) : rootsOf M ⊆ rootsOf L := by
  apply (sum_total_iff h (rootsOf L)).mp
  rw [← Finset.sum_congr rfl he,← hs]
  exact (sum_total_iff hL _).mpr (Finset.Subset.refl _)

theorem perm_of_roots (h : valid L) (g : valid M) (hs : size L = size M)
    (he : ∀ t ∈ rootsOf L, ∀ j, 1 ≤ j → j ≤ size L →
      profile L t j = profile M t j) : L.Perm M := by
  have ht (t) (ht : t ∈ rootsOf L) : total L t = total M t := by
    rw [← profile_total (le_refl (size L)),← profile_total hs.ge]
    by_cases hn : size L = 0
    · simp [hn]
    exact he t ht _ (by omega) le_rfl
  have hu := roots_subset g hs h ht
  apply (profile_iff h g).mpr
  intro t j
  by_cases hm : t ∈ rootsOf L
  · by_cases hj : size L ≤ j
    · rw [profile_total hj,profile_total (hs.ge.trans hj),ht t hm]
    cases j with
    | zero => simp
    | succ j => exact he t hm _ (by omega) (by omega)
  rw [profile_off hm,profile_off (mt (@hu t) hm)]

theorem Records.similar_on_roots [Field K] [IsAlgClosed K]
    {T U : End K (Fin n → K)} (h : Records T L) (g : Records U M)
    (he : ∀ t ∈ rootsOf L, ∀ j, 1 ≤ j → j ≤ n →
      finrank K (ker (shift T t ^ j)) = finrank K (ker (shift U t ^ j))) :
    Similar T U := by
  apply (h.similar_iff g).mpr
  refine perm_of_roots h.pos g.pos (h.dim.trans g.dim.symm) ?_
  intro t ht j hj hj'
  rw [h.eqn,g.eqn]
  apply he t ht j hj
  simpa [h.dim] using hj'

end FiniteHilbert.Segre
