import FiniteHilbert.ExtendBlockCompression
import FiniteHilbert.SingularBlockCost

/-! Realize the roots of the residual and one fresh root for each unit of the index sum. -/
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

theorem witness_flag (ha : Compression.Decomposition A L H)
    (hh : ShowsRoots (tensor H) S) (hm : m + L.length = n) :
    ∃ (g : Vec m →ₗ[ℂ] Vec n) (T : Finset ℂ), S ⊆ T ∧ T.card = L.sum + S.card ∧
      ShowsRoots (tensor (pull A g LinearMap.id)) T := by
  induction ha generalizing m with
  | done =>
    simp only [List.length_nil,add_zero] at hm
    subst m
    exact ⟨LinearMap.id,S,Finset.Subset.refl _,(zero_add _).symm,by rwa [pull_id]⟩
  | @step n b r k A B H L hk ha ih =>
    have hd := hk.dim
    have ht := ha.size_eq
    rw [cost_eq] at ht
    rw [List.length_cons] at hm
    obtain ⟨f,T,hs,he,hf⟩ := ih hh (m := b-L.length) (by omega)
    obtain ⟨g,U,hu,hc,hg⟩ := extend_compression hk hf (p := m) (by omega)
    exact ⟨g,U,hs.trans hu,by rw [hc,he,List.sum_cons,add_assoc],hg⟩

theorem witness_compression (ha : Compression.Decomposition A L H)
    (hh : SymSq.Fixed.Has H N) (hm : m + L.length = n) :
    ∃ (g : Vec m →ₗ[ℂ] Vec n) (D : Blocks ℂ),
      SymSq.Fixed.Has (pull A g LinearMap.id) D ∧ L.sum + (rootsOf N).card ≤ (rootsOf D).card := by
  have he : ShowsRoots (tensor H) (rootsOf N) :=
    ⟨hh.choose,fun t ht hr ↦ (off_support hh t).mp hr ht⟩
  obtain ⟨g,T,_,hc,h,hg⟩ := witness_flag ha he hm
  obtain ⟨D,hr⟩ := record (op h)
  refine ⟨g,D,⟨h,hr⟩,?_⟩
  rw [← hc]
  exact Finset.card_le_card fun t ht ↦ Classical.byContradiction fun hn ↦
    hg t ht ((off_support ⟨h,hr⟩ t).mpr hn)

end FiniteHilbert.Segre.Kronecker
