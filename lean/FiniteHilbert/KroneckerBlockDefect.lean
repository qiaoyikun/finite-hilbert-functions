import FiniteHilbert.KroneckerRelationKernel
import FiniteHilbert.KroneckerNodeVectors

/-! Compute every relation dimension of one singular block by rank-nullity. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem balance_rank (k j : ℕ) :
    finrank ℂ (LinearMap.range (balance k j)) = min j k := by
  apply le_antisymm
  · refine le_min ((balance k j).finrank_range_le.trans_eq (choices_dim k j)) ?_
    simpa only [Vec,finrank_pi,Fintype.card_fin] using (LinearMap.range (balance k j)).finrank_le
  let f (i : Fin (min j k)) := i.castLE (min_le_right j k)
  let b (i : Fin (min j k)) : Vec k := basisVector (f i)
  have hi : LinearIndependent ℂ b := by
    rw [show b = (Pi.basisFun ℂ (Fin k)) ∘ f by
      funext i; rw [Function.comp_apply,Pi.basisFun_apply]; rfl]
    exact (Pi.basisFun ℂ (Fin k)).linearIndependent.comp f (Fin.castLE_injective _)
  have hs : Submodule.span ℂ (Set.range b) ≤ LinearMap.range (balance k j) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact basis_mem i
  have := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hi,Fintype.card_fin] at this

theorem block_defect (k j : ℕ) : defect (block k) j = j-k := by
  rw [block_defect_eq]
  have h := (balance k j).finrank_range_add_finrank_ker
  rw [balance_rank,choices_dim] at h
  omega

end FiniteHilbert.Segre.Kronecker
