import FiniteHilbert.RankedMerge

/-! The size left after a cut is invariant under pure collisions. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}
variable {other : List (Blocks K)} {c : ℕ}

def tails (rows : List (Blocks K)) (c : ℕ) := size (rows.drop c).flatten

theorem Ranked.drop (hr : Ranked rows) (c : ℕ) : Ranked (rows.drop c) := by
  induction hr generalizing c with
  | nil => simp; exact Ranked.nil
  | cons hn hv ht hb hr ih =>
    cases c with
    | zero => exact .cons hn hv ht hb hr
    | succ c => exact ih c

theorem Ranked.merge_tails (hr : Ranked rows) {K' : Type*} (f : K → K') :
    tails (mergeRows rows f) = tails rows := by
  funext c
  rw [tails,mergeRows,← List.map_drop]
  exact (hr.drop c).joined_size f

theorem roots_append (P Q : Blocks K) :
    rootsOf (P ++ Q) = rootsOf P ∪ rootsOf Q := by simp [rootsOf]

theorem Ranked.merge_support (hr : Ranked rows) {K' : Type*} (f : K → K') :
    rootsOf (joined rows f) = (rootsOf rows.flatten).image f := by
  have he (R : Blocks K') : rootsOf (pack R) = rootsOf R := by
    simp [rootsOf,pack,rowOf,Function.comp_def]
  induction hr with
  | nil => simp [rootsOf]
  | cons _ _ _ _ _ ih =>
    rw [joined_cons,List.flatten_cons]
    rw [roots_append,roots_append,he,ih,Finset.image_union]
    congr 1
    ext t
    simp [rootsOf,relabel,Function.comp_def]

end FiniteHilbert.Segre.Collision
