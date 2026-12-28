import FiniteHilbert.BinaryMinorTests

/-! Rank tests for two independent linear factors and for a repeated factor. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {F : Forms 2} {s a b c d : ℂ}

theorem probe_two (F : Forms 2) :
    probe two F = ![F (point 0 1),F (point 1 0),F (point 1 1)] := by
  funext i
  fin_cases i <;> rfl

theorem rank_square (u : Fin 3 → ℂ) (hs : s ≠ 0) (h : a ≠ 0 ∨ b ≠ 0)
    (he : u = ![s*a^2,2*s*a*b,s*b^2]) : qrank u = 1 := by
  have hz : delta u = 0 := by rw [he]; simp [delta]; ring
  have hn : u ≠ 0 := by
    intro hu
    rcases h with ha|hb
    · have hi := congrFun (he.symm.trans hu) 0
      simp [ha,hs] at hi
    have hi := congrFun (he.symm.trans hu) 2
    simp [hb,hs] at hi
  simp [qrank,hn,hz]

theorem quadratic_distinct (hs : s ≠ 0) (hd : a*d-b*c ≠ 0)
    (h : ∀ x y, F (point x y) = s * (4*(a*x+b*y)*(c*x+d*y))) :
    qrank (coefficients (probe two F)) = 2 := by
  have hz : delta (coefficients (probe two F)) = -16*s^2*(a*d-b*c)^2 := by
    rw [probe_two]
    simp [delta,coefficients,h]
    ring
  rw [qrank,hz,if_pos]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) (pow_ne_zero _ hd)

theorem quadratic_repeated (hs : s ≠ 0) (hd : a*d-b*c ≠ 0)
    (h : ∀ x y, F (point x y) = s * (-(c*x+d*y)^2)) :
    qrank (coefficients (probe two F)) = 1 := by
  have hn : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! hv
    exact hd (by simp [hv])
  apply rank_square _ (neg_ne_zero.mpr hs) hn
  rw [probe_two]
  funext i
  fin_cases i <;> simp [coefficients,h]
  ring

end FiniteHilbert.Segre.Four.Probe
