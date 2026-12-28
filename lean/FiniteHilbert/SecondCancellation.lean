import FiniteHilbert.FirstCancellation

/-! The short chain removes exactly the negative powers. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

def correction (p q : ℕ) (t : ℂ) (s : ℕ) : ℂ :=
  if s < q then -(t^(p-q) * shear (p-q) t (p-1-s)) else 0

def shortMoment (p q : ℕ) (t : ℂ) (s : ℕ) : ℂ :=
  if q ≤ s ∧ s < p then -(t^(2*(s-q))) else 0

theorem correction_support (p q : ℕ) (t : ℂ) (s : ℕ) (hs : q ≤ s) :
    correction p q t s = 0 := if_neg (by omega)

theorem shear_product {s : ℕ} (ht : t ≠ 0) (hs : q ≤ s) (hl : s < p) :
    t^(p-q) * shear (p-q) t (p-1-s) = -(t^(2*(s-q))) := by
  rw [shear,← mul_div_assoc,div_eq_iff (pow_ne_zero _ ht),mul_neg,neg_mul,← pow_add,← pow_add]
  congr 2
  omega

theorem conv_cross (hq : q ≤ p) (ht : t ≠ 0) (s : ℕ) :
    conv p (shear (p-q) t) (crossMoment p q t) s + correction p q t s =
      shortMoment p q t s := by
  have e (z : ℕ → ℂ) : conv p z (crossMoment p q t) s =
      t^(p-q) * conv p z (delta p) s := by
    simp only [conv,crossMoment,Finset.mul_sum,mul_left_comm _ (t^(p-q))]
  rw [e,conv_delta (le_refl p),correction,shortMoment]
  by_cases h : s < q
  · rw [if_pos (show s < p by omega),if_pos h,if_neg (by omega),add_neg_cancel]
  rw [if_neg h,add_zero]
  by_cases hl : s < p
  · rw [if_pos hl,if_pos (by omega),shear_product ht (by omega) hl]
  rw [if_neg hl,if_neg (by omega),mul_zero]

end FiniteHilbert.Segre.Deformation
