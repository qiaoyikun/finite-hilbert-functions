import FiniteHilbert.ChartFactors

/-! The three opposite pairs are disjoint exactly away from the special parameters on the good chart. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}

omit [CharZero K] in
theorem centered_good (h : Good (a+1)) : a ≠ 0 ∧ a+1 ≠ 0 ∧ a-1 ≠ 0 := by
  refine ⟨fun e ↦ h.2.1 (by rw [e,zero_add]),h.1,fun e ↦ h.2.2 ?_⟩
  rw [sub_eq_zero.mp e,one_add_one_eq_two]

omit [CharZero K] in
theorem nonzero_triple (h : Good (a+1)) (hq : q a ≠ 0) :
    a ≠ 0 ∧ left a ≠ 0 ∧ right a ≠ 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := centered_good h
  exact ⟨h₀,div_ne_zero h₁ (denoms hq).1,div_ne_zero h₂ (denoms hq).2⟩

theorem separate (h : Good (a+1)) (hp : p a ≠ 0) (hq : q a ≠ 0) :
    a^2 ≠ left a^2 ∧ a^2 ≠ right a^2 ∧ left a^2 ≠ right a^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := centered_good h
  obtain ⟨hn,hm⟩ := denoms hq
  refine ⟨fun e ↦ ?_,fun e ↦ ?_,fun e ↦ ?_⟩
  · have he := (square_factor hn).mpr (show a^2 = ((a+1)/(3*a-1))^2 from e)
    apply mul_ne_zero (mul_ne_zero h₂ hm) hp
    unfold p
    linear_combination he
  · have he := (square_factor hm).mpr (show a^2 = ((a-1)/(3*a+1))^2 from e)
    apply mul_ne_zero (mul_ne_zero h₁ hn) hp
    unfold p
    linear_combination he
  rw [left,right,div_pow,div_pow,
    div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hm)] at e
  apply mul_ne_zero (mul_ne_zero (show (16:K) ≠ 0 by norm_num) h₀) hp
  unfold p
  linear_combination e

end FiniteHilbert.Segre.Four.Chart
