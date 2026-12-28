import FiniteHilbert.ChainConvolution

/-! The apparent poles on the long chain cancel by a two-term recurrence. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

def longMoment (p : ℕ) (t : ℂ) (s : ℕ) : ℂ :=
  delta (p-1) s - t^2 * delta p s

def crossMoment (p q : ℕ) (t : ℂ) (s : ℕ) : ℂ :=
  t^(p-q) * delta p s

def shear (h : ℕ) (t : ℂ) (l : ℕ) : ℂ :=
  -(t^h) / t^(2*(l+1))

theorem long_support (p : ℕ) (t : ℂ) (s : ℕ) (hs : p ≤ s) :
    longMoment p t s = 0 := by
  simp [longMoment,delta,show s+1 ≠ p-1 by omega,show s+1 ≠ p by omega]

theorem shear_zero (h : ℕ) (ht : t ≠ 0) : t^2 * shear h t 0 = -(t^h) := by
  unfold shear
  norm_num
  field_simp
  ring

theorem shear_succ (h l : ℕ) (ht : t ≠ 0) :
    t^2 * shear h t (l+1) = shear h t l := by
  unfold shear
  rw [show 2*(l+1+1) = 2*(l+1)+2 by omega,pow_add]
  field_simp
  ring

theorem conv_long (p q : ℕ) (ht : t ≠ 0) (s : ℕ) :
    conv p (shear (p-q) t) (longMoment p t) s = crossMoment p q t s := by
  have e (z : ℕ → ℂ) : conv p z (longMoment p t) s =
      conv p z (delta (p-1)) s - t^2 * conv p z (delta p) s := by
    simp only [conv,longMoment,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,
      mul_left_comm _ (t^2)]
  rw [e,conv_delta (by omega : p-1 ≤ p),conv_delta (le_refl p),crossMoment,delta]
  by_cases hl : s < p-1
  · rw [if_pos hl,if_pos (by omega),if_neg (by omega),
      show p-1-s = p-1-1-s+1 by omega,shear_succ _ _ ht,mul_zero,sub_self]
  rw [if_neg hl]
  by_cases hs : s < p
  · rw [if_pos hs,if_pos (by omega),show p-1-s=0 by omega,shear_zero _ ht]
    ring
  rw [if_neg hs,if_neg (by omega),mul_zero,mul_zero,sub_zero]

end FiniteHilbert.Segre.Deformation
