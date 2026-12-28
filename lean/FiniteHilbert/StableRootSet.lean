import FiniteHilbert.StableScalars
import FiniteHilbert.DistinctProduct

/-! Finite stable sets and monic separable polynomials over the given subfield. -/
noncomputable section
namespace FiniteHilbert.Parameters

open IntermediateField Module
variable {k : Subfield ℂ} {x y : ℂ} {S T : Set ℂ} {σ : ℂ ≃+* ℂ}
open Polynomial Dense
open scoped Classical

theorem StableScalars.product (h : StableScalars k S) (hf : S.Finite) :
    distinctProduct hf.toFinset ∈ Polynomial.lifts k.subtype := by
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  refine ⟨⟨_,fixed_iff_mem.mp ?_⟩,rfl⟩
  intro σ hσ
  have hs : hf.toFinset.map σ.toEquiv.toEmbedding = hf.toFinset := by
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact hf.mem_toFinset.mpr (h (hf.mem_toFinset.mp hy) hσ)
  have he : (distinctProduct hf.toFinset).map σ.toRingHom = distinctProduct hf.toFinset := by
    rw [distinctProduct,Polynomial.map_prod]
    conv_rhs => arg 1; rw [← hs]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl (fun x _ ↦ by
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      rfl)
  exact (coeff_map σ.toRingHom n).symm.trans (congrArg (fun q : ℂ[X] ↦ q.coeff n) he)

set_option synthInstance.maxHeartbeats 80000 in
theorem StableScalars.polynomial (h : StableScalars k S) (hf : S.Finite) :
    ∃ p : Polynomial k, p.Monic ∧ p.Separable ∧ p.natDegree = S.ncard ∧ p.rootSet ℂ = S := by
  obtain ⟨p,hp⟩ := (mem_lifts _).mp (h.product hf)
  change p.map (algebraMap k ℂ) = _ at hp
  have hm : p.Monic := by
    rw [← monic_map_iff (f := algebraMap k ℂ),hp]
    exact distinctProduct_monic _
  refine ⟨p,hm,?_,?_,?_⟩
  · rw [← separable_map (algebraMap k ℂ),hp]
    exact distinctProduct_separable _
  · rw [← natDegree_map (algebraMap k ℂ),hp,distinctProduct_degree,Set.ncard_eq_toFinset_card _ hf]
  ext z
  rw [mem_rootSet_of_ne hm.ne_zero,← eval_map_algebraMap,hp,distinctProduct_zero,hf.mem_toFinset]

set_option synthInstance.maxHeartbeats 80000 in
theorem roots_stable (p : Polynomial k) : StableScalars k (p.rootSet ℂ) := by
  intro z hz σ hσ
  let f : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ hσ.1 _ r.property⟩
  obtain ⟨hp,he⟩ := mem_rootSet.mp hz
  change f z ∈ p.rootSet ℂ
  rw [mem_rootSet_of_ne hp,aeval_algHom_apply,he,map_zero]

end FiniteHilbert.Parameters
