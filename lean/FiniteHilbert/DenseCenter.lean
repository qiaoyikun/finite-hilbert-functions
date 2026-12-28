import FiniteHilbert.DensePolynomial
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Centering from ordinary coefficients, with no root search. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


def translation (r : ℕ) (a : ℕ → K) : K := -a (r-1) / ((r : K) * a r)

def shifted (r : ℕ) (a : ℕ → K) (t : K) (j : ℕ) : K :=
  ∑ i ∈ Finset.range (r+1), a i * (t^(i-j) * (i.choose j : K))

/-- The argument i is the weight, so the corresponding exponent is r-i. -/
def centeredCoeff (r : ℕ) (a : ℕ → K) (i : ℕ) : K :=
  shifted r a (translation r a) (r-i) / a r

theorem translation_map (ι : K →+* L) (r : ℕ) (a : ℕ → K) :
    translation r (ι ∘ a) = ι (translation r a) := by
  simp [translation]

theorem centered_map (ι : K →+* L) (r : ℕ) (a : ℕ → K) :
    centeredCoeff r (ι ∘ a) = ι ∘ centeredCoeff r a := by
  ext i
  simp [centeredCoeff,shifted,translation_map]

theorem shift_coeff (φ : K →+* ℂ) (r : ℕ) (a : ℕ → K) (t : K) (j : ℕ) :
    φ (shifted r a t j) = ((expand φ r a).comp (X + C (φ t))).coeff j := by
  simp only [shifted,expand,map_sum,map_mul,map_pow,map_natCast,sum_comp,
    mul_comp,C_comp,pow_comp,X_comp,finset_sum_coeff,coeff_C_mul,coeff_X_add_C_pow]

theorem Reads.centered (h : Reads φ n a p) (hr : r = p.natDegree) (i : ℕ) :
    φ (centeredCoeff r a i) =
      (p.comp (X + C (φ (translation r a)))).coeff (r-i) / p.leadingCoeff := by
  have hh := h.shrink (hr ▸ h.bound : r ≤ n) hr.symm.le
  rw [centeredCoeff,map_div₀,shift_coeff,hh.eq,hh.coeff r le_rfl,hr,leadingCoeff]

end FiniteHilbert.Dense
