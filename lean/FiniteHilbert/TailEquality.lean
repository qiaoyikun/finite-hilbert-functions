import FiniteHilbert.TailDominance

/-! Equality of the unlabelled totals leaves no room for a strict labelled transfer. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}
open Deformation
variable {other : List (Blocks K)} {c : ℕ}

theorem totals_size_le (hl : valid L) (h : ∀ t, total L t ≤ total M t) : size L ≤ size M := by
  rw [← (sum_total_iff hl (rootsOf L)).mpr (Finset.Subset.refl _)]
  exact (Finset.sum_le_sum fun t _ ↦ h t).trans (sum_total_le ..)

theorem totals_eq (hl : valid L) (hm : valid M) (h : ∀ t, total L t ≤ total M t)
    (he : size L = size M) (t : K) : total L t = total M t := by
  let S := insert t (rootsOf L ∪ rootsOf M)
  have ha : rootsOf L ⊆ S := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hb : rootsOf M ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hs : ∑ a ∈ S, total L a = ∑ a ∈ S, total M a := by
    rw [(sum_total_iff hl S).mpr ha,(sum_total_iff hm S).mpr hb,he]
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ h a)).mp hs t (Finset.mem_insert_self ..)

theorem Ranked.tails_le (hr : Ranked rows) (hs : Ranked other)
    (hd : Dominates rows.flatten other.flatten) : tails rows ≤ tails other :=
  fun c ↦ totals_size_le (hr.drop c).valid_flat ((hr.dominates_iff hs).mp hd c)

theorem Ranked.tails_perm (hr : Ranked rows) (hs : Ranked other)
    (hd : Dominates rows.flatten other.flatten) (he : tails rows = tails other) :
    rows.flatten.Perm other.flatten := by
  have hh : Dominates other.flatten rows.flatten := by
    apply (hs.dominates_iff hr).mpr
    intro c t
    exact (totals_eq (hr.drop c).valid_flat (hs.drop c).valid_flat
      ((hr.dominates_iff hs).mp hd c) (congrFun he c) t).ge
  exact (profile_iff hr.valid_flat hs.valid_flat).mpr fun t j ↦ le_antisymm (hd t j) (hh t j)

end FiniteHilbert.Segre.Collision
