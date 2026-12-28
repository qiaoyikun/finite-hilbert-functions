import FiniteHilbert.MinimumEndpoints

/-! Beyond the local cutoff, each new power adds one until saturation. -/
namespace FiniteHilbert.PencilIndex

variable {n i j k m : ℕ} {f g p q : ℕ → ℕ}

theorem MinimumPair.power_growth (h : MinimumPair n f g) (j : ℕ) :
    min (f n) (g j + 1) ≤ g (j+1) := by
  rw [h.minimum]
  intro i hi
  unfold weightedValue
  rw [Nat.succ_mul]
  rcases hi.eq_or_lt with he|he
  · rw [he,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact min_le_left _ _
  have hu := h.upper hi j
  omega

theorem MinimumPair.next_power (h : MinimumPair n f g) (hj : f n < 2*(j+1)) :
    g (j+1) = min (f n) (g j + 1) := by
  apply le_antisymm
  · apply le_min (h.cap _)
    obtain ⟨i,hi,he⟩ := h.realized j
    by_cases hl : 2 ≤ n-i
    · have hu := Nat.mul_le_mul_left j hl
      have hb := h.cap (j+1)
      omega
    have hu := h.upper hi (j+1)
    rw [Nat.succ_mul] at hu
    omega
  exact h.power_growth j

theorem MinimumPair.long_power_le (h : MinimumPair n f g) (hp : MinimumPair n p q)
    (hm : f n ≤ p n) (ht : ∀ j, 1 ≤ j → 2*j ≤ f n → g j ≤ q j) (j : ℕ) :
    g j ≤ q j := by
  induction j with
  | zero => rw [h.start,hp.start]
  | succ j ih =>
    by_cases hj : 2*(j+1) ≤ f n
    · exact ht _ (by omega) hj
    rw [h.next_power (by omega)]
    exact (min_le_min hm (Nat.succ_le_succ ih)).trans (hp.power_growth j)

end FiniteHilbert.PencilIndex
