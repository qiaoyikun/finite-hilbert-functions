import FiniteHilbert.ImageLayers

/-!
# Separating the first loss of dimension from the subsequent losses
-/
namespace FiniteHilbert.Coordinates

inductive Leading (u v : ℕ) : ℕ → ℕ → ℕ → Prop
  | step {m q c a b} (h : Layers v m q c) (he : a+b = u) :
      Leading u v (m+a) (q+b) (c+a*b)

namespace Layers
variable {u v m q c : ℕ}

theorem widen (h : Layers v m q c) (hv : v ≤ u) : Layers u m q c := by
  induction h with
  | nil => exact .nil
  | step _ he ih => exact ih.step (he.trans hv)

end Layers

namespace Leading

variable {u v m q c : ℕ}

theorem swap (h : Leading u v m q c) : Leading u v q m c := by
  cases h with
  | @step m q c a b h he =>
    rw [mul_comm a b]
    exact .step h.swap (by omega)

theorem layers (h : Leading u v m q c) (hv : v ≤ u) : Layers u m q c := by
  cases h with
  | step h he => exact .step (h.widen hv) he.le

theorem pair (h : Leading u v m q c) (hm : m = 2) (hv : v ≤ u) :
    c+4 ≤ 2*u ∨ c+2 ≤ u+v := by
  cases h with
  | @step m q c a b h he =>
    have hh := h.cost
    rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl|rfl|rfl
    · rw [show m = 2 by omega] at hh
      rw [zero_mul]
      omega
    · rw [show m = 1 by omega,one_mul] at hh
      rw [one_mul]
      omega
    rw [show m = 0 by omega,zero_mul] at hh
    omega

theorem pencil (h : Leading u v m q c) (hm : min m q = 2) (hv : v ≤ u) :
    c+4 ≤ 2*u ∨ c+2 ≤ u+v := by
  rcases le_total m q with h'|h'
  · exact h.pair ((min_eq_left h').symm.trans hm) hv
  exact h.swap.pair ((min_eq_right h').symm.trans hm) hv

end Leading

end FiniteHilbert.Coordinates
