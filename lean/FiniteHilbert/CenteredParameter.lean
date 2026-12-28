import FiniteHilbert.ChartReadback

/-! Clear the parameter equality at infinity and characterize the three excluded slopes. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open TerminalQuartic

theorem label_eq (x y : ℂ) :
    label (x+1) = label (y+1) ↔ p x ^ 3 * q y ^ 2 = p y ^ 3 * q x ^ 2 := by
  constructor
  · simp only [label_formula,add_sub_cancel_right]
    by_cases hx : q x = 0
    · by_cases hy : q y = 0 <;> simp [hx,hy]
    by_cases hy : q y = 0
    · simp [hx,hy]
    rw [if_neg hx,if_neg hy,Option.some.injEq,
      div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))]
    intro h
    linear_combination -h/1728
  intro h
  refine Aligned.eq ?_ (not_null _) (not_null _)
  rw [Aligned,form_I,form_I,form_J,form_J,add_sub_cancel_right,add_sub_cancel_right]
  linear_combination h / 80621568

theorem pole_iff (x : ℂ) : label (x+1) = none ↔ q x = 0 := by
  simp [label_formula]

theorem special_iff (x : ℂ) : label x = some special ↔ ¬ Good x := by
  constructor
  · intro he hx
    obtain ⟨t,_,ht⟩ := chart_value hx
    exact t.property (ht.symm.trans he)
  intro h
  simp only [Good,not_and_or,not_not] at h
  rcases h with rfl | rfl | rfl <;> norm_num [label_formula,p,q,special]

def fiber (t : Parameter) := {x : ℂ | label x = t.val}

theorem mem_fiber : x ∈ fiber t ↔ ∃ h : Good x, simple (good_iff.mp h) = generic t := by
  constructor
  · intro he
    have hx : Good x := by
      by_contra h
      exact t.property ((show label x = t.val from he).symm.trans ((special_iff _).mpr h))
    exact ⟨hx,(generic_iff hx t).mpr he⟩
  rintro ⟨h,he⟩
  exact (generic_iff h t).mp he

end FiniteHilbert.Segre.Four.Chart
