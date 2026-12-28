import FiniteHilbert.ImageLayers

/-!
# The cost of selecting more than one direction in the same layer

If each selected multiplicity is at most one, the cost is at most
the total unselected dimension. Otherwise the sum of the squares
of the selected multiplicities exceeds their sum by at least two.
-/
namespace FiniteHilbert.Coordinates.Layers

variable {u m q c j : ℕ}

theorem collision (h : Layers u m q c) : c ≤ q ∨ c+m+2 ≤ m*u := by
  induction h with
  | nil => simp
  | @step m q c a b h he ih =>
    rw [add_mul]
    rcases show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega with rfl|rfl|ha
    · simp only [zero_mul]
      omega
    · simp only [one_mul]
      omega
    right
    have hh := h.cost
    have hb := Nat.mul_le_mul_left a he
    rw [mul_add] at hb
    have hn : a+2 ≤ a*a := by nlinarith
    omega

theorem reduce_symm (h : Layers u m q c) (hm : j ≤ m) (hq : j ≤ q) :
    ∃ c', Layers u j (m+q-j) c' ∧ c+j*(m+q-j) ≤ m*q+c' := by
  rcases le_total m q with ho|ho
  · rw [show m+q-j=q+(m-j) by omega]
    exact h.reduce hm ho
  rw [show m+q-j=m+(q-j) by omega,mul_comm m q]
  exact h.swap.reduce hq ho

theorem two (h : Layers u m q c) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    c + 2*(m+q) ≤ m*q + 2*u ∨
      (c + 2*(m+q) ≤ m*q + 2*u + 2 ∧ c + (m+q) ≤ m*q + 2) := by
  obtain ⟨c',hc',he⟩ := h.reduce_symm hm hq
  have := hc'.cost
  rcases hc'.collision with h|h <;> omega

theorem three (h : Layers u m q c) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hn : 10 ≤ m+q) (hu : u+4 ≤ m+q) : c + 2*(m+q) ≤ m*q + 2*u := by
  obtain ⟨c',hc',he⟩ := h.reduce_symm hm hq
  have := hc'.cost
  rcases hc'.collision with h|h <;> omega

end FiniteHilbert.Coordinates.Layers
