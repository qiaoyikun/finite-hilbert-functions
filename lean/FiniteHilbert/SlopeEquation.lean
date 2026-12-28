import FiniteHilbert.RealSlopeEquation
import FiniteHilbert.ChartReadback

/-! A single cleared equation for all finite parameters, with an explicit embedding lemma. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}

omit [CharZero K] in
theorem map_equation {L : Type*} [Field L] (ι : K →+* L) (r z : K) :
    ι (equation r z) = equation (ι r) (ι z) := by
  simp [equation,p,q,map_ofNat]

theorem equation_denominator (h : equation a b = 0) : q b ≠ 0 := by
  intro he
  simp [equation,he] at h
  have hi : 3*p b + q b = 4 := by unfold p q; ring
  rw [h,he] at hi
  norm_num at hi

theorem finite_label (x y : ℂ) :
    label (x+1) = some y ↔ equation y x = 0 := by
  rw [label_formula,add_sub_cancel_right]
  by_cases h : q x = 0
  · rw [if_pos h]
    exact iff_of_false (by simp) (fun he ↦ equation_denominator he h)
  rw [if_neg h,Option.some.injEq,div_eq_iff (mul_ne_zero (by norm_num : (64 : ℂ) ≠ 0) (pow_ne_zero 2 h))]
  unfold equation
  constructor <;> intro he <;> linear_combination -he

end FiniteHilbert.Segre.Four.Chart
