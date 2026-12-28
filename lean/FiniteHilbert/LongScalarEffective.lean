import FiniteHilbert.LongScalarStandard
import FiniteHilbert.LongScalarTable

/-! Rational coefficient input for the complex isomorphism test. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {n d e : ℕ} {a b : ℕ → ℚ}
variable (hd : 2 ≤ d) (hl : d < e)


theorem reads_polynomial (n : ℕ) (a : ℕ → ℚ) :
    Reads (Rat.castHom ℂ) n a (polynomial n a) := by
  refine ⟨polynomial_degree n a,fun i hi ↦ ?_⟩
  rw [polynomial_coeff,if_pos hi]
  rfl

theorem standard_rational :
    standard (d-2) a = standard (d-2) b ↔
      atPolynomial hd hl.le (polynomial (d-2) a) =
      atPolynomial hd hl.le (polynomial (d-2) b) :=
  standard_iff hd hl (reads_polynomial _ _) (reads_polynomial _ _)

theorem canonical_rational (a : ℕ → ℚ) :
    atPolynomial hd hl.le (polynomial (d-2) (canonical (d-2) a)) =
    atPolynomial hd hl.le (polynomial (d-2) a) := by
  rw [canonical_class hd hl (reads_polynomial _ a),(reads_polynomial _ _).eq]

theorem canonical_eq {K : Type*} [Field K] [DecidableEq K] {a b : ℕ → K} :
    canonical n a = canonical n b ↔ standard n a = standard n b := by
  rw [standard_eq]
  refine ⟨fun h i _ ↦ congrFun h i,fun h ↦ funext fun i ↦ ?_⟩
  by_cases hi : i ≤ n
  · exact h i hi
  rw [canonical_spec,canonical_spec,if_neg (mt (fun h ↦ h.trans (last_le n a)) hi),
    if_neg (mt (fun h ↦ h.trans (last_le n b)) hi)]

theorem canonical_idem {K : Type*} [Field K] [DecidableEq K] (φ : K →+* ℂ)
    (n : ℕ) (a : ℕ → K) : canonical n (canonical n a) = canonical n a := by
  have hd : 2 ≤ n+2 := by omega
  have hl : n+2 < n+3 := by omega
  exact canonical_eq.mpr ((standard_iff hd hl (reads_expand φ _ _) (reads_expand φ _ _)).mpr
    (canonical_class hd hl (reads_expand φ _ a)).symm)

end FiniteHilbert.LongScalar
