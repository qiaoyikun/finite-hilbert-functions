import FiniteHilbert.InverseMinimum

/-! The terminal value of the convex sequence bounds its transform. -/
namespace FiniteHilbert.PencilIndex

variable {n i j k m : ℕ} {f g p q : ℕ → ℕ}

theorem MinimumPair.realized (h : MinimumPair n f g) (j : ℕ) :
    ∃ i ≤ n, g j = j*(n-i) + f i := by
  by_contra! he
  apply Nat.not_succ_le_self (g j)
  rw [h.minimum]
  exact fun i hi ↦ Nat.succ_le_of_lt ((h.upper hi j).lt_of_ne (he i hi))

theorem MinimumPair.start (h : MinimumPair n f g) : g 0 = 0 := by
  have hu := h.upper (Nat.zero_le n) 0
  have he := h.bound 0 (Nat.zero_le _)
  simp only [Nat.zero_mul] at hu
  omega

theorem MinimumPair.cap (h : MinimumPair n f g) (j : ℕ) : g j ≤ f n := by
  simpa using h.upper (le_refl n) j

theorem MinimumPair.stop (h : MinimumPair n f g) (hj : n ≤ j) : g j = f n := by
  apply le_antisymm (h.cap j)
  rw [h.minimum]
  intro i hi
  unfold weightedValue
  rcases hi.eq_or_lt with he|he
  · rw [he,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
  have hu := Nat.le_mul_of_pos_right j (show 0 < n-i by omega)
  have hb := h.bound n le_rfl
  omega

end FiniteHilbert.PencilIndex
