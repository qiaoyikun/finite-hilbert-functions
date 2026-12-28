import FiniteHilbert.LongScalarNormal
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The affine polynomial of a scalar tail

The argument n is the degree bound d-2. The leading coefficient may vanish.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

open Polynomial

def encode (n : ℕ) (t : Coeff) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (n+1), C ((n.choose i : ℂ) * t i) * Polynomial.X^i

variable {n i : ℕ}

theorem encode_coeff (n : ℕ) (t : Coeff) (i : ℕ) :
    (encode n t).coeff i = (n.choose i : ℂ) * t i := by
  simp only [encode,finset_sum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,Nat.lt_succ_iff]
  split_ifs with hi
  · rfl
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi),Nat.cast_zero,zero_mul]

theorem encode_degree (n : ℕ) (t : Coeff) : (encode n t).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [encode_coeff,Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]

theorem encode_inj (h : encode n t = encode n s) (hi : i ≤ n) : t i = s i := by
  have he := congrArg (fun p : Polynomial ℂ ↦ p.coeff i) h
  simp only [encode_coeff] at he
  exact mul_left_cancel₀ (show (n.choose i : ℂ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos hi).ne') he

def decode (n : ℕ) (p : Polynomial ℂ) (i : ℕ) := p.coeff i / (n.choose i : ℂ)

theorem encode_decode {p : Polynomial ℂ} (hp : p.natDegree ≤ n) :
    encode n (decode n p) = p := by
  ext i
  rw [encode_coeff,decode]
  by_cases h : i ≤ n
  · exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos h).ne')
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (lt_of_not_ge h)),zero_div,mul_zero]

theorem encode_eval (n : ℕ) (t : Coeff) (z : ℂ) :
    (encode n t).eval z = ∑ i ∈ Finset.range (n+1), n.choose i * t i * z^i := by
  simp [encode,eval_finset_sum]

theorem read_polynomial (hd : 2 ≤ d) (h : Presented A x y e d (rows t)) (z : ℂ) :
    y^2 * (x+z • y)^(d-2) = (encode (d-2) t).eval z • x^e := by
  rw [add_comm x,add_pow,Finset.mul_sum,encode_eval,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hw := h.top (d-2-i) (i+2) (by omega) (by omega)
  rw [rows_add] at hw
  have hp : y^2 * (((z • y)^i * x^(d-2-i)) * ↑((d-2).choose i)) =
      ↑((d-2).choose i) * (z^i • (x^(d-2-i) * y^(i+2))) := by
    rw [smul_pow,Algebra.smul_def,Algebra.smul_def,pow_add]
    ring
  rw [hp,hw,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,map_natCast]
  ring

end FiniteHilbert.LongScalar
