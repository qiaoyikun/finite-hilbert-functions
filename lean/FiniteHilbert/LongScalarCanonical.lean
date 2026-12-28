import FiniteHilbert.LongScalarCanonicalLift

/-! Canonicalization produces another polynomial for the same algebra. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.Weights
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

variable [DecidableEq K]

variable (hd : 2 ≤ d) (hl : d < e)


theorem at_origin_iff (hp : p.natDegree ≤ d-2) :
    atPolynomial hd hl.le p = origin hd hl.le ↔ p = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]; rfl⟩
  change _ = atPolynomial hd hl.le 0 at h
  obtain ⟨t,w,c,_,hc,he⟩ := (atPolynomial_eq hd hl hp (by simp)).mp h
  apply Polynomial.funext
  intro z
  rw [eval_zero]
  exact (mul_eq_zero.mp ((he z).symm.trans eval_zero)).resolve_left hc

omit [DecidableEq K] in
theorem centers_class (h : Reads φ (d-2) a p) (hz : p ≠ 0) :
    ∃ u : Vec p.natDegree, (∑ i, u i) = 0 ∧
      atPolynomial hd hl.le p = algebra hd hl.le u ∧
      ∀ i, φ (centeredCoeff p.natDegree a i) = (split u).coeff (p.natDegree-i) := by
  obtain ⟨u,hu,hh,hc⟩ := centered_data h hz rfl
  exact ⟨u,hu,(atPolynomial_eq hd hl h.bound (by simpa using h.bound)).mpr hh,hc⟩

theorem canonical_class (h : Reads φ (d-2) a p) :
    atPolynomial hd hl.le p = atPolynomial hd hl.le (expand φ (d-2) (canonical (d-2) a)) := by
  by_cases hz : p = 0
  · rw [canonical_zero (h.zero_iff.mpr hz),hz]
    simp [Dense.expand]
  obtain ⟨u,_,hu,hc⟩ := centers_class hd hl h hz
  obtain ⟨w,hw,he⟩ := canonical_lift h rfl hc
  rw [hu,he]
  exact (algebra_eq hd hl h.bound).mpr ⟨0,w,Equiv.refl _,hw,fun i ↦ by simp⟩

end FiniteHilbert.LongScalar
