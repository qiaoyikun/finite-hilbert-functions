import FiniteHilbert.ProjectivePowers

/-! A rank test in affine coordinates, with the point at infinity included. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

open FiniteHilbert.Operator LinearMap
variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

structure RankChange (T : End K U) (S : End K V) (a b c d : K) : Prop where
  det : a*d-b*c ≠ 0
  infinity : finrank K (range (line T a b)) = finrank K U
  affine : ∀ (t : K) (j : ℕ), 1 ≤ j → j ≤ finrank K U →
    powerRank T (c-t*a) (d-t*b) j = ranks S t j

theorem power_shift (T : End K U) (t : K) (j : ℕ) :
    powerRank T (-t) 1 j = ranks T t j := by
  have he : line T (-t) 1 = shift T t := by
    rw [line,shift,one_smul,neg_smul,add_comm,sub_eq_add_neg]
  unfold powerRank
  rw [he]
  rfl

variable [FiniteDimensional K U]

theorem Fraction.rank_change (h : Fraction T S u a b c d) :
    RankChange T S a b c d := by
  refine ⟨h.det,finrank_range_of_inj h.injective,fun t j _ _ ↦ ?_⟩
  simpa only [power_shift,one_mul,neg_mul,neg_add_eq_sub] using h.power_rank (-t) 1 j

theorem RankChange.bijective (h : RankChange T S a b c d) :
    Function.Bijective (line T a b) := by
  have hs : Function.Surjective (line T a b) := by
    rw [← range_eq_top]
    by_contra hn
    exact (Submodule.finrank_lt hn).ne h.infinity
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

theorem RankChange.fraction (h : RankChange T S a b c d) :
    ∃ D : End K U, Fraction T D (LinearEquiv.refl K U) a b c d := by
  let e := LinearEquiv.ofBijective _ h.bijective
  refine ⟨(line T c d).comp e.symm.toLinearMap,h.det,fun x ↦ ?_⟩
  change line T c d x = line T c d (e.symm (e x))
  rw [e.symm_apply_apply]

end FiniteHilbert.RegularPencil
