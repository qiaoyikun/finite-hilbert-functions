import FiniteHilbert.SumPresentations
import FiniteHilbert.SegreSum

/-! Pairs whose ratio has a given block record. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.RegularPencil FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n d : ℕ} {L M : Blocks ℂ} {P : Pair V} {Q : Pair W}

def Carries (P : Pair V) (L : Blocks ℂ) : Prop :=
  Function.Injective P.base ∧ ∃ T : End ℂ V, Records T L ∧
    ∀ x y, P.next x y = P.base (T x) y

theorem Carries.dim (h : Carries P L) : size L = finrank ℂ V := by
  obtain ⟨_,_,ht,_⟩ := h
  exact ht.dim

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Carries.sum (h : Carries P L) (k : Carries Q M) :
    Carries (P.sum Q) (L ++ M) := by
  obtain ⟨hi,T,ht,he⟩ := h
  obtain ⟨hj,S,hs,hf⟩ := k
  exact ⟨sum_injective hi hj,T.prodMap S,ht.prod hs,
    fun x y ↦ congrArg₂ (· + ·) (he x.1 y.1) (hf x.2 y.2)⟩

theorem Carries.standard (h : Carries P L) (e : Vec n ≃ₗ[ℂ] V) :
    ∃ g : Regular (tensor (P.projection e)) first, Records (op g) L := by
  have hd := h.dim.trans e.finrank_eq.symm
  obtain ⟨hi,T,ht,he⟩ := h
  have hp : Presents T P.base P.next :=
    ⟨P.base,LinearMap.id,fun _ _ ↦ rfl,he⟩
  exact ⟨P.regular e hi,ratio_records _ (P.present e hp) ht (by simpa [Vec] using hd)⟩

end FiniteHilbert.Segre.Collision
