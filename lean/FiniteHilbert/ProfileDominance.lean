import FiniteHilbert.ProfileSupport

/-! A pointwise increase at fixed size cannot redistribute root multiplicities. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

def Dominates (L M : Blocks K) : Prop :=
  ∀ a j, profile L a j ≤ profile M a j

theorem Dominates.totals (h : Dominates L M) (hl : valid L)
    (hs : size L = size M) (a : K) : total L a = total M a := by
  have ht (t : K) : total L t ≤ total M t := by
    rw [← profile_total (le_refl (size L)),← profile_total hs.ge]
    exact h t _
  refine (ht a).eq_or_lt.resolve_right fun ha ↦ ?_
  let S := insert a (rootsOf L)
  have hm : a ∈ S := Finset.mem_insert_self a _
  have he : ∑ t ∈ S, total L t = size L :=
    (sum_total_iff hl S).mpr (Finset.subset_insert _ _)
  have hv := Finset.sum_lt_sum (s := S) (fun t _ ↦ ht t) ⟨a,hm,ha⟩
  rw [he,hs] at hv
  exact (sum_total_le M S).not_gt hv

theorem Dominates.full (h : Dominates L M) (hl : valid L)
    (hs : size L = size M) (a : K) (hj : size L ≤ j) :
    profile L a j = profile M a j := by
  rw [profile_total hj,profile_total (hs.ge.trans hj),h.totals hl hs]

end FiniteHilbert.Segre.Deformation
