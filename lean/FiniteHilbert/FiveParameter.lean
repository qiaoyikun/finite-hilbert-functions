import FiniteHilbert.FiveCubic

/-! A rational invariant and a rational representative for each point of the projective line. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}


/-- The missing affine coordinate denotes the point at infinity. -/
def parameter {K : Type*} [Field K] [DecidableEq K] (p q : K) : Option K :=
  if q = 0 then none else some (-4*p^3/(27*q^2))

def linear : Option ℂ → ℂ
  | none => 1
  | some t => -3*t

def constant : Option ℂ → ℂ
  | none => 0
  | some t => if t = 0 then 1 else 2*t

def form (t : Option ℂ) := cubic (linear t) (constant t)

theorem nonzero_pair (t : Option ℂ) : linear t ≠ 0 ∨ constant t ≠ 0 := by
  cases t with
  | none => exact .inl one_ne_zero
  | some t =>
    by_cases h : t = 0
    · exact .inr (by simp [constant,h])
    exact .inl (mul_ne_zero (by norm_num) h)

theorem parameter_invariant {w : ℂ} (hw : w ≠ 0) (p q : ℂ) :
    parameter (w^2*p) (w^3*q) = parameter p q := by
  by_cases hq : q = 0
  · simp [parameter,hq]
  simp only [parameter,if_neg (mul_ne_zero (pow_ne_zero 3 hw) hq),if_neg hq]
  congr 1
  field_simp
  ring

theorem parameter_form (t : Option ℂ) :
    parameter (linear t) (constant t) = t := by
  cases t with
  | none => simp [parameter,constant]
  | some t =>
    by_cases h : t = 0
    · simp [parameter,constant,linear,h]
    have hn : 2*t ≠ 0 := mul_ne_zero (by norm_num) h
    simp only [parameter,linear,constant,if_neg h,if_neg hn]
    congr 1
    field_simp
    ring

theorem form_inj : Affine (form s) (form t) ↔ s = t := by
  rw [form,form,affine_cubic]
  constructor
  · rintro ⟨w,hw,hp,hq⟩
    exact (parameter_form s).symm.trans ((parameter_invariant hw _ _).symm.trans
      (by rw [← hp,← hq,parameter_form]))
  rintro rfl
  exact ⟨1,one_ne_zero,by simp⟩


theorem normal_form (h : p ≠ 0 ∨ q ≠ 0) :
    Affine (cubic p q) (form (parameter p q)) := by
  rw [form,affine_cubic,parameter]
  by_cases hq : q = 0
  · have hp : p ≠ 0 := h.resolve_right (not_ne_iff.mpr hq)
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq p⁻¹ (by decide : 0 < 2)
    have hn : w ≠ 0 := fun he ↦ inv_ne_zero hp (by simpa [he] using hw.symm)
    exact ⟨w,hn,by simp [hq,linear,hw,inv_mul_cancel₀ hp],by simp [hq,constant]⟩
  rw [if_neg hq]
  by_cases hp : p = 0
  · obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (by decide : 0 < 3)
    have hn : w ≠ 0 := fun he ↦ inv_ne_zero hq (by simpa [he] using hw.symm)
    exact ⟨w,hn,by simp [hp,linear],by simp [hp,constant,hw,inv_mul_cancel₀ hq]⟩
  have ht : -4*p^3/(27*q^2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hq))
  refine ⟨-2*p/(3*q),div_ne_zero (mul_ne_zero (by norm_num) hp) (mul_ne_zero (by norm_num) hq),?_,?_⟩
  · rw [linear]
    field_simp
    ring
  rw [constant,if_neg ht]
  field_simp
  ring

end FiniteHilbert.LongScalar.Five
