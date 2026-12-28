import FiniteHilbert.LongScalarMean
import FiniteHilbert.DenseCanonical

/-! The effective coordinates are realized by a dilation of the centered roots. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.Weights
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

variable [DecidableEq K]


theorem canonical_lift (h : Reads φ n a p) (hr : r = p.natDegree)
    (hs : ∀ i, φ (centeredCoeff r a i) = (split u).coeff (r-i)) :
    ∃ w : ℂ, w ≠ 0 ∧ expand φ n (canonical n a) = split (fun j ↦ w*u j) := by
  have he : last n a = r := h.last_eq.trans hr.symm
  obtain ⟨w,hw,hl⟩ := coordinate_lift r (φ ∘ centeredCoeff r a)
  refine ⟨w,hw,?_⟩
  rw [split_scale u hw]
  ext j
  rw [expand_coeff,canonical_spec,he]
  by_cases hj : j ≤ r
  · rw [if_pos (hj.trans (he ▸ last_le n a)),if_pos hj,← coordinate_map,
      hl _ (by omega),Function.comp_apply,hs,coeff_scaleRoots,split_degree,
      Nat.sub_sub_self hj,mul_comm]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_scaleRoots,split_degree]; omega)]
  simp [hj]

theorem dilation_of_centered {u v : Vec r} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (h : Affine (split u) (split v)) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, i ≤ r →
      (split v).coeff (r-i) = w^i * (split u).coeff (r-i) := by
  obtain ⟨t,w,s,hw,hs⟩ := affine_split.mp h
  have he : split v = (split u).scaleRoots w := by
    rw [← split_perm v s,no_translation hu hv s hs,split_scale u hw]
  refine ⟨w,hw,fun i hi ↦ ?_⟩
  rw [he,coeff_scaleRoots,split_degree,Nat.sub_sub_self hi,mul_comm]

end FiniteHilbert.LongScalar
