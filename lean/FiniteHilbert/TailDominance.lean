import FiniteHilbert.TailLengths
import FiniteHilbert.RankedCut
import FiniteHilbert.ProfileDominance

/-! Pointwise comparison of the lengths below every cut is equivalent to dominance. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}
open Deformation
variable {other : List (Blocks K)} {c : ℕ}

theorem total_append (L M : Blocks K) (a : K) :
    total (L ++ M) a = total L a + total M a := by simp [total]

theorem Ranked.contact (hr : Ranked rows) (t : K) (j : ℕ) :
    ∃ c, profile rows.flatten t j = j*c + total (rows.drop c).flatten t := by
  induction hr with
  | nil => exact ⟨0,by simp⟩
  | @cons R rows _ _ ht hb _ ih =>
    by_cases hj : j ≤ total R t
    · obtain ⟨c,hc⟩ := ih
      refine ⟨c+1,?_⟩
      rw [List.flatten_cons,profile_append,ht.profile_eq,min_eq_left hj,List.drop_succ_cons,
        hc,Nat.mul_succ]
      omega
    have hm : maxAt rows.flatten t ≤ j := by
      refine maxAt_le fun z hz he ↦ ?_
      subst t
      exact (hb z hz).trans (le_of_not_ge hj)
    refine ⟨0,?_⟩
    rw [List.drop_zero,List.flatten_cons,profile_append,ht.profile_eq,
      min_eq_right (le_of_not_ge hj),profile_max _ _ hm,total_append,mul_zero,zero_add]

theorem Ranked.dominates_iff (hr : Ranked rows) (hs : Ranked other) :
    Dominates rows.flatten other.flatten ↔
      ∀ c t, total (rows.drop c).flatten t ≤ total (other.drop c).flatten t := by
  constructor
  · intro h c t
    let j := maxAt (rows.drop c).flatten t
    have hu := (h t j).trans (hs.cut_le c t j)
    rw [hr.cut_eq c t] at hu
    exact Nat.le_of_add_le_add_left hu
  intro h t j
  obtain ⟨c,he⟩ := hs.contact t j
  rw [he]
  exact (hr.cut_le c t j).trans (Nat.add_le_add_left (h c t) _)

end FiniteHilbert.Segre.Collision
