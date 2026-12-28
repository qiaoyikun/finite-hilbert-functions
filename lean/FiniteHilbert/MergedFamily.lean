import FiniteHilbert.PolynomialRootPair
import FiniteHilbert.HankelRecord
import FiniteHilbert.RankedMerge

/-! Assembling all the cyclic rows over the same root tuple. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.RegularPencil FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n d : ℕ} {L M : Blocks ℂ} {P : Pair V} {Q : Pair W}
variable {F : Vec n → Pair V} {G : Vec n → Pair W} {ι : ℂ → Fin n}

theorem Ranked.family {rows : List (Blocks ℂ)} (hr : Ranked rows) (ι : ℂ → Fin n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (F : Vec n → Pair V), Varies F ∧ ∀ v, Carries (F v) (joined rows (v ∘ ι)) := by
  induction hr with
  | nil =>
    refine ⟨Vec 0,inferInstance,inferInstance,inferInstance,_,varies_row [] ι,fun v ↦ ?_⟩
    simpa [pack,rowOf,relabel,rootsOf] using row_carries valid_nil (v ∘ ι)
  | @cons R rows _ hv _ _ _ ih =>
    obtain ⟨W,hw,hm,hd,G,hg,hc⟩ := ih
    refine ⟨Vec (size R) × W,inferInstance,inferInstance,inferInstance,_,
      (varies_row R ι).sum hg,fun v ↦ ?_⟩
    exact (row_carries hv (v ∘ ι)).sum (hc v)

end FiniteHilbert.Segre.Collision
