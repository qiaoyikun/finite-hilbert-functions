import FiniteHilbert.BinaryMonomials
import FiniteHilbert.TerminalPairing

/-!
# The binomial coefficient in the last-layer pairing
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

open Polynomial

theorem coeff_linear_power (a b : ℂ) (hq : q ≤ d) :
    ((C a * Polynomial.X + C b)^d).coeff (d-q) =
      (d.choose q : ℂ) * (a^(d-q) * b^q) := by
  rw [add_pow,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,mul_pow,← C_eq_natCast,← C_pow,coeff_mul_C,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (d-q)]
  · rw [if_pos rfl,Nat.sub_sub_self hq,Nat.choose_symm hq]
    ring
  · intro i _ hi
    simp [hi.symm]
  intro hn
  simp only [Finset.mem_range] at hn
  omega

theorem polar_xy (h : Paired (two L) (two M)) (z : Form L) (hq : q ≤ deg M) :
    (Nat.choose (deg L) q : ℂ) * h.polar z (xy M q hq) =
      coefficient L (deg L-q) z := by
  have hd : deg L = deg M := h.degree
  have he : (Nat.choose (deg L) q : ℂ) • h.flip.polar (xy M q hq) =
      coefficient L (deg L-q) := by
    apply power_ext
    intro x
    rw [LinearMap.smul_apply,h.flip.polar_power,sample_xy]
    change _ * ((x (0 : Fin 2))^(deg M-q) * x (1 : Fin 2)^q) =
      (dehom L (purePower _ x)).coeff (deg L-q)
    rw [dehom_pure,← hd,coeff_linear_power _ _ (by omega)]
  rw [h.polar_symm]
  exact DFunLike.congr_fun he z

end FiniteHilbert.BinaryForms
