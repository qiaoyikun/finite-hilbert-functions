import FiniteHilbert.DisjointBlockRoots

/-! Add a block to a restriction and retain the specified roots. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {l : Dual ℂ (Vec 2)}
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {F : PairMap U} {G : PairMap V} {S T : Finset ℂ}
variable {p : ℕ}

theorem extend_compression (hk : SplitBlock A k B) {f : Vec r →ₗ[ℂ] Vec m}
    (h : ShowsRoots (tensor (pull B f LinearMap.id)) S) (hp : p = 2*k+r) :
    ∃ (g : Vec p →ₗ[ℂ] Vec n) (T : Finset ℂ), S ⊆ T ∧ T.card = k + S.card ∧
      ShowsRoots (tensor (pull A g LinearMap.id)) T := by
  obtain ⟨c,hc,hd⟩ := fresh_nodes k S
  obtain ⟨a,ha⟩ := translated_trim k c
  obtain ⟨e,he⟩ := split_iff.mp hk
  have hu : finrank ℂ (Vec p) = finrank ℂ ((Vec k × Vec k) × Vec r) := by
    simp only [finrank_prod,Vec,finrank_pi,Fintype.card_fin]
    omega
  let d := LinearEquiv.ofFinrankEq _ _ hu
  let g := e.symm.toLinearMap.comp ((a.prodMap f).comp d.toLinearMap)
  refine ⟨g,translatedNodes k c ∪ S,Finset.subset_union_right,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hc,hd]
  refine (ha.sum h).transport ⟨d,fun x y ↦ ?_⟩
  rw [tensor_pull,LinearMap.id_apply,he,orth_apply,orth_apply,tensor_pull,LinearMap.id_apply]
  simp only [g,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
  rfl

end FiniteHilbert.Segre.Kronecker
