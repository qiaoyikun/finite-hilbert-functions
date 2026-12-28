import FiniteHilbert.MinorQuadratics

/-! On the three binary cubic root types the Hessian has ranks two, one and zero. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {F : Forms 2} {s a b c d : ℂ}

theorem probe_three (F : Forms 2) :
    probe three F = ![F (point 0 1),F (point 1 0),F (point 1 1),F (point 1 (-1))] := by
  funext i
  fin_cases i <;> rfl

theorem cubic_triple (h : ∀ x y, F (point x y) = s * (-2*(c*x+d*y)^3)) :
    qrank (hessian (probe three F)) = 0 := by
  have he : hessian (probe three F) = 0 := by
    rw [probe_three]
    funext i
    fin_cases i <;> simp [hessian,h] <;> ring
  simp [he,qrank,delta]

theorem cubic_double (hs : s ≠ 0) (hd : a*d-b*c ≠ 0)
    (h : ∀ x y, F (point x y) = s * (-2*(a*x+b*y)^2*(c*x+d*y))) :
    qrank (hessian (probe three F)) = 1 := by
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hv
    exact hd (by simp [hv])
  have ht : -16*s^2*(a*d-b*c)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) (pow_ne_zero _ hd)
  apply rank_square _ ht hn
  rw [probe_three]
  funext i
  fin_cases i <;> simp [hessian,h] <;> ring

set_option maxHeartbeats 600000 in
theorem cubic_distinct (hs : s ≠ 0) (hd : a*d-b*c ≠ 0)
    (h : ∀ x y, F (point x y) =
      s * (2*(c*x+d*y)*(4*(c*x+d*y)^2-(a*x+b*y)^2))) :
    qrank (hessian (probe three F)) = 2 := by
  let m := -16*s^2*(a*d-b*c)^2
  have he : hessian (probe three F) =
      ![m*(a^2+12*c^2),2*m*(a*b+12*c*d),m*(b^2+12*d^2)] := by
    rw [probe_three]
    funext i
    fin_cases i <;> simp [hessian,h,m] <;> ring
  have hz : delta (hessian (probe three F)) = 48*m^2*(a*d-b*c)^2 := by
    rw [he]
    simp [delta]
    ring
  have hm : m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) (pow_ne_zero _ hd)
  rw [qrank,hz,if_pos]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hm)) (pow_ne_zero _ hd)

end FiniteHilbert.Segre.Four.Probe
