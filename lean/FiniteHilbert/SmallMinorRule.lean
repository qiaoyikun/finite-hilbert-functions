import FiniteHilbert.MinimumEndpoints

/-! Below the local cutoff, read successive orders backwards by subtracting one. -/
namespace FiniteHilbert.PencilIndex

variable {n i j k m : ℕ} {f g p q : ℕ → ℕ}

theorem MinimumPair.order_growth (h : MinimumPair n f g) (hi : i < n) :
    f i ≤ f (i+1) - 1 := by
  obtain ⟨j,hj,he⟩ := h.contact hi.le
  cases j with
  | zero => rw [h.start,Nat.zero_mul,Nat.zero_add] at he; omega
  | succ j =>
    have hu := h.upper (show i+1 ≤ n from hi) (j+1)
    rw [weight_step (j+1) hi] at he
    omega

theorem MinimumPair.prev_order (h : MinimumPair n f g) (hi : i < n)
    (hm : f n < 2*(n-i)) : f i = f (i+1) - 1 := by
  apply le_antisymm (h.order_growth hi)
  obtain ⟨j,_,he⟩ := h.contact (show i+1 ≤ n from hi)
  by_cases hj : 2 ≤ j
  · have hu := Nat.mul_le_mul_right (n-(i+1)) hj
    have hc := h.cap j
    omega
  have hu := h.upper hi.le j
  rw [weight_step j hi] at hu
  omega

theorem MinimumPair.small_le (h : MinimumPair n f g) (hp : MinimumPair n p q)
    (hs : ∀ i ≤ n, 2*(n-i) ≤ p n → f i ≤ p i) (i : ℕ) (hi : i ≤ n) :
    f i ≤ p i := by
  induction hi using Nat.decreasingInduction with
  | self => exact hs _ le_rfl (by simp)
  | of_succ i hi ih =>
    by_cases hc : 2*(n-i) ≤ p n
    · exact hs _ (by omega) hc
    rw [hp.prev_order hi (lt_of_not_ge hc)]
    exact (h.order_growth hi).trans (Nat.sub_le_sub_right ih _)

end FiniteHilbert.PencilIndex
