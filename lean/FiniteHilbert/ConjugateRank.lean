import FiniteHilbert.PointRank

/-!
# Rank is invariant under conjugation fixing the base field
-/

noncomputable section
open AlgebraicIndependent
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {σ : ℂ ≃+* ℂ} {ι : Type}

private theorem independent_image (h : Fixes k B σ) {S : Set ℂ}
    (hs : (matroid k ℂ).Indep S) : (matroid k ℂ).Indep (σ '' S) := by
  let f : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ h.1 _ r.property⟩
  have ha : AlgebraicIndependent k ((↑) : S → ℂ) := matroid_indep_iff.mp hs
  have hi : AlgebraicIndependent k (σ ∘ ((↑) : S → ℂ)) :=
    ha.map' (f := f) σ.injective
  have he : Set.range (σ ∘ ((↑) : S → ℂ)) = σ '' S := by
    rw [Set.range_comp,Subtype.range_val]
  rw [← he]
  exact matroid_indep_iff.mpr hi.coe_range

private theorem rank_image_le (h : Fixes k B σ) (S : Set ℂ) :
    (matroid k ℂ).eRk S ≤ (matroid k ℂ).eRk (σ '' S) := by
  obtain ⟨I,hi⟩ := (matroid k ℂ).exists_isBasis S (Set.subset_univ _)
  have hj := (independent_image h hi.indep).encard_le_eRk_of_subset
    (Set.image_mono hi.subset)
  rw [← hi.encard_eq_eRk]
  exact (σ.injective.injOn.encard_image).symm.le.trans hj

theorem Fixes.trSize_image (h : Fixes k B σ) (S : Set ℂ) :
    trSize k (σ '' S) = trSize k S := by
  have hr := rank_image_le h.symm (σ '' S)
  have he : σ.symm '' (σ '' S) = S := by
    rw [← Set.image_comp,show (σ.symm ∘ σ) = id by funext x; simp,Set.image_id]
  rw [he] at hr
  exact congrArg ENat.toNat (le_antisymm hr (rank_image_le h S))

theorem Fixes.rankAt_image (h : Fixes k ∅ σ) (B : Set ℂ) (x : ι → ℂ) :
    rankAt k (σ '' B) (σ ∘ x) = rankAt k B x := by
  rw [rankAt,Set.range_comp,← Set.image_union,h.trSize_image,h.trSize_image,rankAt]

theorem Fixes.point (h : Fixes k B σ) (x : ι → ℂ) :
    trSize k (Set.range (σ ∘ x)) = trSize k (Set.range x) := by
  rw [Set.range_comp,h.trSize_image]

end FiniteHilbert.Parameters
