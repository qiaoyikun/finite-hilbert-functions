import FiniteHilbert.PencilRankChange

/-! The ranks of the powers after one scalar coordinate change are sufficient. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

open FiniteHilbert.Operator LinearMap
variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

variable [FiniteDimensional K U] [FiniteDimensional K V] [IsAlgClosed K]

theorem RankChange.realize (h : RankChange T S a b c d) (hd : finrank K U = finrank K V) :
    ∃ u, Fraction T S u a b c d := by
  obtain ⟨D,hD⟩ := h.fraction
  have he : SameRanks D S := by
    refine ⟨hd,fun t m hp hm ↦ ?_⟩
    exact (hD.rank_change.affine t m hp hm).symm.trans (h.affine t m hp hm)
  obtain ⟨g,hg⟩ := he.similar
  refine ⟨g,h.det,fun x ↦ ?_⟩
  have hx : line T c d x = D (line T a b x) := hD.eqn x
  rw [hx,hg]

theorem projective_iff (hd : finrank K U = finrank K V) :
    ProjectiveSimilarity T S ↔ ∃ a b c d, RankChange T S a b c d := by
  constructor
  · rintro ⟨u,a,b,c,d,h⟩
    exact ⟨a,b,c,d,h.rank_change⟩
  rintro ⟨a,b,c,d,h⟩
  obtain ⟨u,hu⟩ := h.realize hd
  exact ⟨u,a,b,c,d,hu⟩

theorem homogeneous_iff (hd : finrank K U = finrank K V) :
    ProjectiveSimilarity T S ↔ ∃ a b c d : K, a*d-b*c ≠ 0 ∧
      ∀ (r s : K) (j : ℕ), 1 ≤ j → j ≤ finrank K U →
        powerRank T (r*a+s*c) (r*b+s*d) j = powerRank S r s j := by
  constructor
  · rintro ⟨u,a,b,c,d,h⟩
    exact ⟨a,b,c,d,h.det,fun r s j _ _ ↦ h.power_rank r s j⟩
  rintro ⟨a,b,c,d,hdet,hr⟩
  refine (projective_iff hd).mpr ⟨a,b,c,d,hdet,?_,fun t j hp hj ↦ ?_⟩
  · rcases subsingleton_or_nontrivial U with hu|hu
    · exact finrank_range_of_inj (Function.injective_of_subsingleton _)
    have ht := hr 1 0 1 le_rfl finrank_pos
    simp only [one_mul,zero_mul,add_zero] at ht
    rw [powerRank,powerRank,pow_one,pow_one] at ht
    rw [ht,hd]
    apply finrank_range_of_inj
    simpa only [line,one_smul,zero_smul,add_zero] using
      (show Function.Injective (1 : End K V) from Function.injective_id)
  · simpa only [power_shift,one_mul,neg_mul,neg_add_eq_sub] using hr (-t) 1 j hp hj

end FiniteHilbert.RegularPencil
