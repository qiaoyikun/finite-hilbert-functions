import FiniteHilbert.WeightedSlopes
import Mathlib.Data.Finset.Lattice.Fold

/-! The discrete inverse of the weighted minimum formula. -/
namespace FiniteHilbert.PencilIndex

variable {n k : ℕ} {f : ℕ → ℕ}

structure MinimumPair (n : ℕ) (f g : ℕ → ℕ) : Prop where
  convex : ConvexOnRange n f
  bound : ∀ i ≤ n, f i ≤ i
  minimum : ∀ j r, r ≤ g j ↔ ∀ i ≤ n, r ≤ weightedValue n f j i

variable {g f' g' : ℕ → ℕ}

theorem MinimumPair.upper (h : MinimumPair n f g) (hk : k ≤ n) (j : ℕ) :
    g j ≤ j*(n-k) + f k := (h.minimum j _).mp le_rfl k hk

theorem MinimumPair.contact (h : MinimumPair n f g) (hk : k ≤ n) :
    ∃ j ≤ n, g j = j*(n-k) + f k := by
  obtain ⟨j,hj,he⟩ := h.convex.supporting h.bound hk
  exact ⟨j,hj,le_antisymm (h.upper hk j) ((h.minimum j _).mpr he)⟩

theorem MinimumPair.inverse (h : MinimumPair n f g) (hk : k ≤ n) :
    f k = (Finset.range (n+1)).sup (fun j ↦ g j - j*(n-k)) := by
  apply le_antisymm
  · obtain ⟨j,hj,he⟩ := h.contact hk
    exact Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (by
      change f k ≤ g j - j*(n-k)
      omega)
  apply Finset.sup_le
  intro j _
  have := h.upper hk j
  exact Nat.sub_le_iff_le_add'.mpr this

theorem MinimumPair.le_iff (h : MinimumPair n f g) (h' : MinimumPair n f' g') :
    (∀ i ≤ n, f i ≤ f' i) ↔ ∀ j ≤ n, g j ≤ g' j := by
  constructor
  · intro hf j _
    rw [h'.minimum]
    exact fun i hi ↦ (h.upper hi j).trans (Nat.add_le_add_left (hf i hi) _)
  intro hg i hi
  obtain ⟨j,hj,he⟩ := h.contact hi
  have hu := (hg j hj).trans (h'.upper hi j)
  exact Nat.le_of_add_le_add_left (he ▸ hu)

end FiniteHilbert.PencilIndex
