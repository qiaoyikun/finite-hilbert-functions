import FiniteHilbert.RestrictedRecurrence

/-! A verified array update for adding one allowed part size. -/
namespace FiniteHilbert.Segre.Collision

variable {n m k i N : ℕ} {prev : Array ℕ}

def countRow (prev : Array ℕ) (k : ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | i+1 =>
    let a := countRow prev k i
    a.push (prev.getD i 0 + if k ≤ i then a.getD (i-k) 0 else 0)

theorem countRow_size (prev : Array ℕ) (k i : ℕ) : (countRow prev k i).size = i := by
  induction i <;> simp_all [countRow]

theorem countRow_eval (hk : 0 < k) {P Q : ℕ → ℕ}
    (step : ∀ i, Q i = P i + if k ≤ i then Q (i-k) else 0)
    (hp : ∀ i < N, prev.getD i 0 = P i) :
    ∀ i < N, (countRow prev k N).getD i 0 = Q i := by
  induction N with
  | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
  | succ N ih =>
    intro i hi
    have h := ih (fun j hj ↦ hp _ (by omega))
    rw [countRow,Array.getD_eq_getD_getElem?,Array.getElem?_push,countRow_size]
    split
    · subst i
      rw [Option.getD_some,hp _ hi,step N]
      split
      · rw [h _ (by omega)]
      rfl
    exact (Array.getD_eq_getD_getElem?).symm.trans (h i (by omega))

theorem countRow_spec (hk : 0 < k)
    (hp : ∀ i < N, prev.getD i 0 = restricted (k+1) i) :
    ∀ i < N, (countRow prev k N).getD i 0 = restricted k i := by
  refine countRow_eval hk ?_ hp
  intro i
  split
  · exact restricted_rec hk ‹_›
  rw [restricted_base (show i < k+1 by omega),restricted_base (show i < k by omega),add_zero]

end FiniteHilbert.Segre.Collision
