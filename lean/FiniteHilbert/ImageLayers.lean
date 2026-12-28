import FiniteHilbert.InvariantPlaneCost

/-!
# Costs of successive invariant images

In one step a space loses a dimensions inside the plane and b more
outside it. Lifting that plane then needs at most a*b coefficients.
Both the total cost and its symmetry are independent of the order of
the steps.
-/
namespace FiniteHilbert.Coordinates

inductive Layers (u : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil : Layers u 0 0 0
  | step {m q c a b} (h : Layers u m q c) (he : a+b ≤ u) :
      Layers u (m+a) (q+b) (c+a*b)

namespace Layers

variable {u m q c j d : ℕ}

theorem swap (h : Layers u m q c) : Layers u q m c := by
  induction h with
  | nil => exact .nil
  | @step m q c a b h he ih =>
    rw [mul_comm a b]
    exact ih.step (by omega)

theorem cost (h : Layers u m q c) : c + m ≤ m*u := by
  induction h with
  | nil => simp
  | @step m q c a b h he ih =>
    rw [add_mul]
    by_cases ha : a = 0
    · simpa [ha] using ih
    have hb := Nat.mul_le_mul_left a (show b+1 ≤ u by omega)
    rw [mul_add,mul_one] at hb
    omega

theorem remove (h : Layers u m q c) (hm : 0 < m) (hd : q ≤ m+d) :
    ∃ c', Layers u (m-1) (q+1) c' ∧ c ≤ c'+d+1 := by
  induction h with
  | nil => omega
  | @step m q c a b h he ih =>
    by_cases hg : 0 < a ∧ b ≤ a+d
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.1.ne'
      refine ⟨c+a*(b+1),?_,?_⟩
      · rw [show m+a.succ-1=m+a by omega,add_assoc q b 1]
        exact h.step (by omega)
      rw [Nat.succ_mul,mul_add,mul_one]
      omega
    obtain ⟨c',hc',hl⟩ := ih (by omega) (by omega)
    refine ⟨c'+a*b,?_,by omega⟩
    rw [show m+a-1=m-1+a by omega,show q+b+1=q+1+b by omega]
    exact hc'.step he

theorem reduce (h : Layers u m q c) (hj : j ≤ m) (hm : m ≤ q) :
    ∃ c', Layers u j (q+(m-j)) c' ∧ c+j*(q+(m-j)) ≤ m*q+c' := by
  induction m, hj using Nat.le_induction generalizing q c with
  | base =>
    rw [Nat.sub_self,add_zero]
    exact ⟨c,h,by omega⟩
  | succ m hj ih =>
    obtain ⟨c₀,hc₀,he⟩ := h.remove (d := q-(m+1)) (by omega) (by omega)
    rw [Nat.succ_sub_one] at hc₀
    obtain ⟨c',hc',hi⟩ := ih hc₀ (by omega)
    rw [show q+(m.succ-j) = q+1+(m-j) by omega]
    refine ⟨c',hc',?_⟩
    rw [mul_add m,mul_one] at hi
    rw [Nat.succ_mul]
    omega

theorem small (h : Layers u m q c) (hj : j ≤ m) (hm : m ≤ q) :
    c+j*(m+q)+j ≤ m*q+j*u+j^2 := by
  obtain ⟨c',hc',he⟩ := h.reduce hj hm
  have hh := hc'.cost
  rw [show j*(m+q)=j*(q+(m-j))+j^2 by
    rw [sq,← mul_add,show q+(m-j)+j=m+q by omega]]
  omega

theorem saving (h : Layers u m q c) (hj : j ≤ m) (hj' : j ≤ q) :
    c+j*(m+q)+j ≤ m*q+j*u+j^2 := by
  rcases le_total m q with he|he
  · exact h.small hj he
  rw [add_comm m q,mul_comm m q]
  exact h.swap.small hj' he

end Layers

end FiniteHilbert.Coordinates
