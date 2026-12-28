import FiniteHilbert.RankedBlocks

/-! The nullity bound at a horizontal cut is attained by the longest surviving block. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}

theorem profile_max (L : Blocks K) (t : K) (hj : maxAt L t ≤ j) :
    profile L t j = total L t := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    rw [profile_cons,total_cons,ih]
    · by_cases ha : a = t
      · subst a
        have hm : m ≤ j := (le_maxAt (z := (t,m)) (List.mem_cons_self ..)).trans hj
        rw [min_eq_right hm]
      · simp [ha]
    refine maxAt_le fun z hz he ↦ ?_
    subst t
    exact (le_maxAt (List.mem_cons_of_mem _ hz)).trans hj

theorem profile_le (L : Blocks K) (t : K) (j : ℕ) : profile L t j ≤ total L t := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    rw [profile_cons,total_cons]
    split <;> omega

theorem Ranked.cut_le (hr : Ranked rows) (c : ℕ) (t : K) (j : ℕ) :
    profile rows.flatten t j ≤ j*c + total (rows.drop c).flatten t := by
  induction hr generalizing c with
  | nil => simp
  | cons _ _ ht _ _ ih =>
    cases c with
    | zero => simp only [List.drop_zero,mul_zero,zero_add]; exact profile_le _ t j
    | succ c =>
      simp only [List.flatten_cons,profile_append,List.drop_succ_cons,ht.profile_eq,Nat.mul_succ]
      have := ih c
      omega

theorem Ranked.cut_eq (hr : Ranked rows) (c : ℕ) (t : K) :
    let j := maxAt (rows.drop c).flatten t
    profile rows.flatten t j = j*c + total (rows.drop c).flatten t := by
  induction hr generalizing c with
  | nil => simp [maxAt]
  | @cons R rows _ _ ht hb _ ih =>
    cases c with
    | zero =>
      simp only [List.drop_zero,mul_zero,zero_add]
      exact profile_max _ _ le_rfl
    | succ c =>
      have hm : maxAt (rows.drop c).flatten t ≤ total R t := by
        refine maxAt_le fun z hz he ↦ ?_
        subst t
        obtain ⟨S,hs,hz⟩ := List.mem_flatten.mp hz
        exact hb z (List.mem_flatten.mpr ⟨S,List.drop_subset _ _ hs,hz⟩)
      simp only [List.flatten_cons,profile_append,List.drop_succ_cons,ht.profile_eq,
        min_eq_left hm,Nat.mul_succ,ih c]
      omega

end FiniteHilbert.Segre.Collision
