import FiniteHilbert.ChartQuartic

/-! Factor the cleared invariant equation into three quadratics over the coefficient field. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}

def left (x : K) := (x+1)/(3*x-1)
def right (x : K) := (x-1)/(3*x+1)

omit [CharZero K] in
theorem factor (x y : K) :
    p y^3*q x^2 - p x^3*q y^2 =
      27*(y^2-x^2)*(((3*x-1)*y)^2 - (x+1)^2)*(((3*x+1)*y)^2 - (x-1)^2) := by
  unfold p q
  ring

omit [CharZero K] in
theorem denoms (h : q a ≠ 0) : 3*a-1 ≠ 0 ∧ 3*a+1 ≠ 0 := by
  rw [show q a = -((3*a-1)*(3*a+1)) by unfold q; ring, neg_ne_zero, mul_ne_zero_iff] at h
  exact h

omit [CharZero K] in
theorem square_factor (ha : a ≠ 0) : (a*b)^2-c^2 = 0 ↔ b^2 = (c/a)^2 := by
  rw [sub_eq_zero,mul_pow,div_pow,eq_div_iff (pow_ne_zero _ ha),mul_comm (b^2)]

theorem squares (h : q a ≠ 0) :
    p a^3*q b^2 = p b^3*q a^2 ↔ b^2 = a^2 ∨ b^2 = left a^2 ∨ b^2 = right a^2 := by
  rw [eq_comm,← sub_eq_zero,factor,mul_eq_zero,mul_eq_zero,mul_eq_zero,
    or_iff_right (show (27:K) ≠ 0 by norm_num),sub_eq_zero,square_factor (denoms h).1,
    square_factor (denoms h).2,or_assoc]
  rfl

end FiniteHilbert.Segre.Four.Chart
