import FiniteHilbert.InverseMinimum

/-! Test one term of a convex order sequence by its transform. -/
namespace FiniteHilbert.PencilIndex

variable {n k r a : ℕ} {f g f' g' : ℕ → ℕ}

theorem MinimumPair.at_most (h : MinimumPair n f g) (hk : k ≤ n) (a : ℕ) :
    f k ≤ a ↔ ∀ j ≤ n, g j ≤ j*(n-k) + a := by
  refine ⟨fun he j _ ↦ (h.upper hk j).trans (Nat.add_le_add_left he _),fun he ↦ ?_⟩
  obtain ⟨j,hj,ha⟩ := h.contact hk
  exact Nat.le_of_add_le_add_left (ha ▸ he j hj)

theorem MinimumPair.vanish (h : MinimumPair n f g) (hk : k ≤ n)
    (hz : ∀ j ≤ n, g j ≤ j*(n-k)) : f k = 0 :=
  Nat.eq_zero_of_le_zero ((h.at_most hk 0).mpr hz)

theorem MinimumPair.agree (h : MinimumPair n f g) (h' : MinimumPair n f' g')
    (hk : k ≤ n) (he : ∀ j, g j = g' j) : f k = f' k := by
  rw [h.inverse hk,h'.inverse hk,funext he]

end FiniteHilbert.PencilIndex
