import FiniteHilbert.LeadingLayer

/-!
# Reducing to a pencil while retaining the first two image bounds
-/
namespace FiniteHilbert.Coordinates.Leading

variable {u v m q c j d : ℕ}

theorem remove (h : Leading u v m q c) (hm : 0 < m) (hd : q ≤ m+d) :
    ∃ c', Leading u v (m-1) (q+1) c' ∧ c ≤ c'+d+1 := by
  cases h with
  | @step m q c a b h he =>
    by_cases hg : 0 < a ∧ b ≤ a+d
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.1.ne'
      refine ⟨c+a*(b+1),?_,?_⟩
      · rw [show m+a.succ-1=m+a by omega,add_assoc q b 1]
        exact .step h (by omega)
      rw [Nat.succ_mul,mul_add,mul_one]
      omega
    obtain ⟨c',hc',hl⟩ := h.remove (d := d) (by omega) (by omega)
    refine ⟨c'+a*b,?_,by omega⟩
    rw [show m+a-1=m-1+a by omega,show q+b+1=q+1+b by omega]
    exact .step hc' he

theorem reduce (h : Leading u v m q c) (hj : j ≤ m) (hm : m ≤ q) :
    ∃ c', Leading u v j (q+(m-j)) c' ∧ c+j*(q+(m-j)) ≤ m*q+c' := by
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

theorem plane (h : Leading u v m q c) (hv : v ≤ u) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    c + 2*(m+q) ≤ m*q + max (2*u) (u+v+2) := by
  have he : ∃ c', Leading u v 2 (m+q-2) c' ∧ c + 2*(m+q-2) ≤ m*q + c' := by
    rcases le_total m q with ho|ho
    · rw [show m+q-2=q+(m-2) by omega]
      exact h.reduce hm ho
    rw [show m+q-2=m+(q-2) by omega,mul_comm m q]
    exact h.swap.reduce hq ho
  obtain ⟨c',hc',hi⟩ := he
  rcases hc'.pair rfl hv with h'|h' <;> omega

end FiniteHilbert.Coordinates.Leading
