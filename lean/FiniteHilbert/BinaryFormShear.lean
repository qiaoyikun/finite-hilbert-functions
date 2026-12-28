import FiniteHilbert.BinaryMonic
import FiniteHilbert.RootFrames

/-!
# Moving a binary form into the monic chart by a shear
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

def shearAt (s : ℂ) : GL₂ := frame ![1,s] ![0,1] (by simp)

theorem shear_apply (s a : ℂ) : shearAt s ![a,1] = ![a,s*a+1] := by
  ext i
  fin_cases i <;> simp [shearAt,frame_apply,mul_comm]

open Polynomial

variable {s : ℂ} {f : Move (two L)}

theorem shear_xy (hf : Acts f (SymSq.transpose (shearAt s))) (hq : q ≤ deg L) :
    dehom L (action f (xy L q hq)) = Polynomial.X^(deg L-q) * (C s * Polynomial.X+1)^q := by
  apply Polynomial.funext
  intro a
  rw [← coe_aeval_eq_eval,affine_eval,sample_action hf,SymSq.transpose_transpose]
  change sample (H := two L) (shearAt s ![a,1]) _ = _
  rw [shear_apply,sample_xy]
  simp

theorem shear_coefficient (hf : Acts f (SymSq.transpose (shearAt s))) {j}
    (hq : q ≤ deg L) (hj : j ≤ deg L) :
    coefficient L (deg L-j) (action f (xy L q hq)) = (q.choose j : ℂ) * s^(q-j) := by
  change (dehom L (action f (xy L q hq))).coeff _ = _
  rw [shear_xy hf,coeff_X_pow_mul']
  split_ifs with h
  · have he : ((Polynomial.X+1)^q : Polynomial ℂ).comp (C s * Polynomial.X) = (C s * Polynomial.X+1)^q := by simp
    rw [show deg L-j-(deg L-q) = q-j by omega,← he,comp_C_mul_X_coeff,
      coeff_X_add_one_pow,Nat.choose_symm (show j ≤ q by omega)]
  rw [Nat.choose_eq_zero_of_lt (show q < j by omega),Nat.cast_zero,zero_mul]

end FiniteHilbert.BinaryForms
