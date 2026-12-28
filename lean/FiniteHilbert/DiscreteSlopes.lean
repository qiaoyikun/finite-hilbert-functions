import Mathlib.Data.Nat.Basic

/-! Local and global minima of a finite convex sequence. -/
namespace FiniteHilbert.PencilIndex

variable {n k : ℕ} {f : ℕ → ℕ}

def ConvexOnRange (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, i+2 ≤ n → f (i+1) + f (i+1) ≤ f i + f (i+1+1)

theorem ConvexOnRange.up (h : ConvexOnRange n f)
    (hp : f k ≤ f (k+1)) {i : ℕ} (hi : k ≤ i) (hn : i < n) :
    f i ≤ f (i+1) := by
  induction i,hi using Nat.le_induction with
  | base => exact hp
  | succ i _ ih =>
    have := h i (by omega)
    specialize ih (by omega)
    omega

theorem ConvexOnRange.down (h : ConvexOnRange n f) (hk : k < n)
    (hp : f (k+1) ≤ f k) {i : ℕ} (hi : i ≤ k) : f (i+1) ≤ f i := by
  induction k,hi using Nat.le_induction with
  | base => exact hp
  | succ k _ ih =>
    have := h k (by omega)
    exact ih (by omega) (by omega)

theorem ConvexOnRange.minimum (h : ConvexOnRange n f) (hk : k ≤ n)
    (hl : ∀ i, i+1 = k → f k ≤ f i) (hr : k < n → f k ≤ f (k+1))
    (i : ℕ) (hi : i ≤ n) : f k ≤ f i := by
  rcases le_total k i with he|he
  · induction i,he using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi' ih =>
      exact Nat.le_trans (ih (by omega)) (h.up (hr (by omega)) hi' (by omega))
  clear hr
  induction k,he using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hb := hl j rfl
    apply Nat.le_trans hb
    apply ih (by omega)
    intro a ha
    subst j
    exact h.down (k := a+1) (by omega) hb (by omega)

theorem ConvexOnRange.nondec (h : ConvexOnRange n f) (hf : f 0 = 0) (hk : k < n) :
    f k ≤ f (k+1) := h.up (by rw [hf]; exact Nat.zero_le _) (Nat.zero_le _) hk

end FiniteHilbert.PencilIndex
