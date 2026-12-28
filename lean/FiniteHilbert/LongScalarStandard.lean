import FiniteHilbert.LongScalarCanonical

/-! The returned rational coefficient list is a complete invariant of the complex class. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.Weights
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

variable [DecidableEq K]

variable (hd : 2 ≤ d) (hl : d < e)


theorem normalized_eq {u v : Vec r} (hr : last n a = r) (hs : last n b = r)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (ha : ∀ i, φ (centeredCoeff r a i) = (split u).coeff (r-i))
    (hb : ∀ i, φ (centeredCoeff r b i) = (split v).coeff (r-i))
    (he : Affine (split u) (split v)) :
    standard n a = standard n b := by
  obtain ⟨w,hw,h⟩ := dilation_of_centered hu hv he
  have hscl (i) (hi : i ≤ r) : (φ ∘ centeredCoeff r b) i = w^i * (φ ∘ centeredCoeff r a) i := by
    rw [Function.comp_apply,Function.comp_apply,ha,hb,h _ hi]
  apply standard_eq.mpr
  intro j _
  rw [canonical_spec,canonical_spec,hr,hs]
  split
  · apply φ.injective
    rw [← coordinate_map,← coordinate_map,coordinate_scale hw hscl (Nat.sub_le r j)]
  rfl

theorem standard_of_algebra (hr : r ≤ d-2) (hs : l ≤ d-2)
    (ha : last (d-2) a = r) (hb : last (d-2) b = l)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (ha' : ∀ i, φ (centeredCoeff r a i) = (split u).coeff (r-i))
    (hb' : ∀ i, φ (centeredCoeff l b i) = (split v).coeff (l-i))
    (he : algebra hd hl.le u = algebra hd hl.le v) :
    standard (d-2) a = standard (d-2) b := by
  have h := same_length hd hl hr hs he
  cases h
  exact normalized_eq ha hb hu hv ha' hb' (affine_split.mpr ((algebra_eq hd hl hr).mp he))

theorem standard_iff (h : Reads φ (d-2) a p) (g : Reads φ (d-2) b q) :
    standard (d-2) a = standard (d-2) b ↔
      atPolynomial hd hl.le p = atPolynomial hd hl.le q := by
  constructor
  · intro he
    rw [canonical_class hd hl h,canonical_class hd hl g]
    exact congrArg _ ((Dense.expand_inj φ).mpr (standard_eq.mp he))
  intro he
  have hz : p = 0 ↔ q = 0 := by
    rw [← at_origin_iff hd hl h.bound,← at_origin_iff hd hl g.bound,he]
  by_cases hp : p = 0
  · rw [standard,standard,canonical_zero (h.zero_iff.mpr hp),
      canonical_zero (g.zero_iff.mpr (hz.mp hp))]
  obtain ⟨u,hu,ha,ha'⟩ := centers_class hd hl h hp
  obtain ⟨v,hv,hb,hb'⟩ := centers_class hd hl g (hz.not.mp hp)
  exact standard_of_algebra hd hl h.bound g.bound h.last_eq g.last_eq hu hv ha' hb'
    (ha.symm.trans (he.trans hb))

end FiniteHilbert.LongScalar
