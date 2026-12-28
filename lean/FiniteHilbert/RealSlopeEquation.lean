import FiniteHilbert.ChartQuartic

/-! The affine parameter equation over the reals. The closed endpoint is the repeated spectrum. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}

def equation (r z : K) := 64*r*q z^2 + 27*p z^3

omit [CharZero K] in
theorem difference (a : K) : p a^3 - q a^2 = 27*(a*(a^2-1))^2 := by
  unfold p q
  ring

theorem real_denominator {r z : ℝ} (h : equation r z = 0) : q z ≠ 0 := by
  intro he
  simp [equation,he] at h
  unfold p at h
  nlinarith [sq_nonneg z]

theorem real_root (r : ℝ) : (∃ z, equation r z = 0) ↔ r ≤ -27/64 := by
  constructor
  · rintro ⟨z,hz⟩
    have hp := sq_pos_of_ne_zero (real_denominator hz)
    have he := difference z
    unfold equation at hz
    apply le_of_mul_le_mul_right _ hp
    linarith [sq_nonneg (z*(z^2-1))]
  intro hr
  have hc : Continuous (equation r) := by unfold equation p q; fun_prop
  have h₀ : equation r 0 ≤ 0 := by norm_num [equation,p,q]; linarith
  have h₁ : 0 ≤ equation r (1/3) := by norm_num [equation,p,q]
  obtain ⟨z,_,h⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1/3)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h₀,h₁⟩)
  exact ⟨z,h⟩

end FiniteHilbert.Segre.Four.Chart
