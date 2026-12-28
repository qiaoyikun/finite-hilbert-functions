import FiniteHilbert.FiveMinorSeparate
import FiniteHilbert.MinorLines

/-! At infinity the fourth system fixes a root, while the determinant requires exchanging it. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

theorem conflict (w : Vec 2 ≃ₗ[ℂ] Vec 2)
    (h₄ : (system (pair false) 4).map (change w).toLinearMap ≤ system (pair true) 4)
    (h₅ : (system (pair false) 5).map (change w).toLinearMap ≤ system (pair true) 5) :
    False := by
  obtain ⟨a,b,c,d,hu,hw⟩ := changed_point w
  have hb := vanish true (change w (mon 4 0)) (h₄ ⟨_,mon4 false 0,rfl⟩)
  rw [change_apply,hw,mon_point] at hb
  have bz : b = 0 := by simpa using hb
  subst b
  rw [zero_mul,sub_zero] at hu
  obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp hu
  rw [left_line,right_line] at h₅
  have hm : change w (mon 5 2) ∈ Submodule.span ℂ {mon 5 3} :=
    h₅ ⟨_,Submodule.mem_span_singleton_self _,rfl⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  have eq (t : ℂ) : r * t^3 = a^3 * (c + d*t)^2 := by
    simpa [change_apply,hw,mon_point] using congrFun hr (point 1 t)
  have hc : c = 0 := by simpa [ha] using (eq 0).symm
  subst c
  have e₁ : r = a^3 * d^2 := by simpa using eq 1
  have e₂ : -r = a^3 * d^2 := by simpa [show (-1 : ℂ)^3 = -1 by norm_num] using eq (-1)
  apply mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hd)
  linear_combination -e₁/2 - e₂/2

theorem incompatible : ¬ Simultaneous (pair false) (pair true) := by
  rintro ⟨w,hw⟩
  exact conflict w (hw 4).le (hw 5).le

theorem inequivalent : ¬ TensorEquiv (pair false) (pair true) :=
  fun h ↦ incompatible (covariance h)

end FiniteHilbert.Segre.Five.MinorExample
