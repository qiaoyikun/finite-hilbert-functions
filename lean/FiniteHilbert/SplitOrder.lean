import FiniteHilbert.OrderAtSize

/-! A unit increase of the first nullity changes exactly one order. -/
namespace FiniteHilbert.PencilIndex

variable {n k r a : ℕ} {f g f' g' : ℕ → ℕ}

theorem MinimumPair.split_eq (h : MinimumPair n f g) (h' : MinimumPair n f' g')
    (h1 : g 1 = r) (h2 : g 2 = 2*r) (h1' : g' 1 = r+1)
    (he : ∀ j, j ≠ 1 → g j = g' j)
    (hk : k ≤ n) (hne : n-k ≠ r) : f k = f' k := by
  apply le_antisymm
  · apply (h.le_iff h').mpr _ k hk
    intro j _
    by_cases hj : j = 1
    · subst j; omega
    exact (he j hj).le
  rw [h'.at_most hk]
  intro j _
  by_cases hj : j = 1
  · subst j
    have hh := h.upper hk 2
    rw [one_mul]
    omega
  exact (he j hj).ge.trans (h.upper hk j)

theorem MinimumPair.split_at (h : MinimumPair n f g) (h' : MinimumPair n f' g')
    (h0 : ∀ j, g j ≤ j*r) (h1' : g' 1 = r+1) (he : ∀ j, j ≠ 1 → g j = g' j)
    (hk : k ≤ n) (heq : n-k = r) : f k = 0 ∧ f' k = 1 := by
  refine ⟨h.vanish hk (by rw [heq]; exact fun j _ ↦ h0 j),le_antisymm ?_ ?_⟩
  · rw [h'.at_most hk,heq]
    intro j _
    by_cases hj : j = 1
    · rw [hj,h1',one_mul]
    rw [← he j hj]
    exact (h0 j).trans (Nat.le_succ _)
  have hu := h'.upper hk 1
  rw [one_mul] at hu
  omega

end FiniteHilbert.PencilIndex
