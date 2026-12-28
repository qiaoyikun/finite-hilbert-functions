import FiniteHilbert.DistinctProduct
import FiniteHilbert.SeriesDivision

/-! Convert the gcd calculation to a division of reversed polynomials. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n d j k r : ℕ}
variable {a b : ℕ → K} {p g q : ℂ[X]}

def descending (n : ℕ) (a : ℕ → K) : ℕ → K :=
  fun i ↦ if i ≤ n then a (n-i) else 0

theorem Reads.descending (h : Reads φ d a p) (i : ℕ) :
    φ (Dense.descending d a i) = (reflect d p).coeff i := by
  rw [Dense.descending,coeff_reflect]
  by_cases hi : i ≤ d
  · rw [if_pos hi,h.coeff _ (Nat.sub_le _ _),revAt_le hi]
  rw [if_neg hi,map_zero,show revAt d i = i by simp [revAt,hi],
    coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt (lt_of_not_ge hi))]

theorem reflect_constant (g : ℂ[X]) :
    (reflect g.natDegree g).coeff 0 = g.leadingCoeff := by
  rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,leadingCoeff]

theorem Common.reversed (h : Common p (Polynomial.derivative p) g) (hp : p.Monic) :
    let q := distinctProduct p.roots.toFinset
    reflect q.natDegree q * reflect g.natDegree g =
      C ((reflect g.natDegree g).coeff 0) * reflect p.natDegree p := by
  dsimp only
  rw [← reflect_mul _ _ le_rfl le_rfl,h.recover_degree hp,h.recover hp,
    reflect_C_mul,reflect_constant]

theorem read_ascending (h : ∀ i ≤ n, φ (a i) = (reflect n p).coeff i)
    (hp : p.natDegree = n) : Reads φ n (descending n a) p := by
  refine ⟨hp.le,fun i hi ↦ ?_⟩
  rw [descending,if_pos hi,h _ (Nat.sub_le _ _),coeff_reflect,revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self hi]

end FiniteHilbert.Dense
