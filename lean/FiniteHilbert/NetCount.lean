import FiniteHilbert.LeadingLayer

/-!
# Six quadratic monomials, three relations and three outputs
-/
namespace FiniteHilbert.Coordinates.Leading

variable {m q u v c : ℕ}

theorem net (hl : Leading u v m q c) (hm : m = 3) (hq : q = 3)
    (hu : u ≤ 3) (hv : v ≤ u) :
    c+2 ≤ u+v ∨ (u = 2 ∧ v = 2 ∧ c ≤ 3) := by
  cases hl with
  | @step m q c a b hl hs =>
    have hc := hl.cost
    have hd := hl.swap.cost
    have hm' : m ≤ 3 := by omega
    have hq' : q ≤ 3 := by omega
    interval_cases m <;> interval_cases q <;>
      obtain rfl : a = 3-_ := (Nat.sub_eq_of_eq_add' hm.symm).symm <;>
      obtain rfl : b = 3-_ := (Nat.sub_eq_of_eq_add' hq.symm).symm <;>
      omega

end FiniteHilbert.Coordinates.Leading
