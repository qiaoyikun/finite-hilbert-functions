import FiniteHilbert.LongScalarRational

/-! The rational input records the ordinary coefficients, including the constant term. -/
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar

variable {d e n i : ℕ}


noncomputable section
open Polynomial

def polynomial (n : ℕ) (a : ℕ → ℚ) : ℂ[X] :=
  encode n (Rat.castHom ℂ ∘ divided n a)

theorem polynomial_degree (n : ℕ) (a : ℕ → ℚ) :
    (polynomial n a).natDegree ≤ n := encode_degree _ _

theorem polynomial_coeff (n : ℕ) (a : ℕ → ℚ) (i : ℕ) :
    (polynomial n a).coeff i = if i ≤ n then (a i : ℂ) else 0 := by
  rw [polynomial,encode_coeff]
  by_cases hi : i ≤ n
  · have hh : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
    simp [hi,divided,mul_div_cancel₀ _ hh]
  simp [hi,Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

theorem polynomial_of_coeff {p : ℂ[X]} (hp : p.natDegree ≤ n)
    {a : ℕ → ℚ} (h : ∀ i, i ≤ n → p.coeff i = (a i : ℂ)) :
    p = polynomial n a := by
  ext i
  rw [polynomial_coeff]
  split
  · exact h _ ‹_›
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem integer_model (hd : 2 ≤ d) (hl : d < e) (a : ℕ → ℚ) :
    atPolynomial hd hl.le (polynomial (d-2) a) =
      point hd hl.le (fun i ↦ integralRows (d-2) a i) := by
  rw [polynomial,at_encode]
  exact point_scale hd hl (Nat.cast_ne_zero.mpr (multiplier_ne (d-2) a))
    (fun _ h ↦ integralRows_cast a h)

end

end FiniteHilbert.LongScalar
