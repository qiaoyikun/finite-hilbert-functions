import FiniteHilbert.SegreMove
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Explicit choices of projective coordinates for at most three support points. -/
noncomputable section
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {x y z : ℂ}

theorem to_one (x : ℂ) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ a+b*x ≠ 0 ∧ move a b c d x = 0 := by
  exact ⟨1,0,-x,1,by simp,by simp,by simp [move]⟩

theorem to_two (h : x ≠ y) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ a+b*x ≠ 0 ∧ a+b*y ≠ 0 ∧
      move a b c d x = 0 ∧ move a b c d y = 1 := by
  have he := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨y-x,0,-x,1,by simpa using he,by simpa using he,by simpa using he,by simp [move],?_⟩
  simp [move,neg_add_eq_sub,he]

theorem to_three (h : x ≠ y) (i : x ≠ z) (j : y ≠ z) :
    ∃ a b c d, a*d-b*c ≠ 0 ∧ a+b*x ≠ 0 ∧ a+b*y ≠ 0 ∧ a+b*z ≠ 0 ∧
      move a b c d x = 0 ∧ move a b c d y = 1 ∧ move a b c d z = 2 := by
  let b := x+z-2*y
  let a := (z-x)*(y-x)-b*x
  let d := 2*(z-y)
  let c := -d*x
  have hx := sub_ne_zero.mpr (Ne.symm h)
  have hy := sub_ne_zero.mpr (Ne.symm i)
  have hz := sub_ne_zero.mpr (Ne.symm j)
  have hd : d ≠ 0 := mul_ne_zero two_ne_zero hz
  have ha : a+b*x ≠ 0 := by simpa [a] using mul_ne_zero hy hx
  have hb : a+b*y ≠ 0 := by
    rw [show a+b*y = d*(y-x) by unfold a b d; ring]
    exact mul_ne_zero hd hx
  have hc : a+b*z ≠ 0 := by
    rw [show a+b*z = (z-y)*(z-x) by unfold a b; ring]
    exact mul_ne_zero hz hy
  refine ⟨a,b,c,d,?_,ha,hb,hc,?_,?_,?_⟩
  · rw [show a*d-b*c = (a+b*x)*d by unfold c; ring]
    exact mul_ne_zero ha hd
  all_goals
    rw [move,div_eq_iff (by assumption)]
    unfold a b c d
    ring

end FiniteHilbert.Segre.Four
