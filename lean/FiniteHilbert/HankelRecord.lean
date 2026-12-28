import FiniteHilbert.CarriedBlocks
import FiniteHilbert.HankelPencil
import FiniteHilbert.CyclicRecord

/-! The polynomial pair realizes the packed record in fixed dimension. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.RegularPencil FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n d : ℕ} {L M : Blocks ℂ} {P : Pair V} {Q : Pair W}

theorem carries_hankel {p : Polynomial ℂ} (hp : p.Monic) (hd : p.natDegree = n)
    (hr : Records (companionOp p) L) : Carries (hankelPair p n) L := by
  letI := hp.finite_adjoinRoot
  let f := powerMap hp hd
  let T := (f.symm.toLinearMap.comp (companionOp p)).comp f.toLinearMap
  have he (x : Vec n) : f (T x) = companionOp p (f x) := f.apply_symm_apply _
  refine ⟨hankel_injective hp hd,T,hr.transfer ⟨f.symm,fun x ↦ ?_⟩,fun x y ↦ ?_⟩
  · apply f.injective
    rw [he,f.apply_symm_apply,f.apply_symm_apply]
  change hankel p n 1 x y = hankel p n 0 (T x) y
  rw [hankel_apply hp hd,hankel_apply hp hd,pow_one,pow_zero,Module.End.one_apply]
  exact congrArg (fun u ↦ productForm hp u (f y)) (he x).symm

theorem row_carries (hl : valid L) (w : ℂ → ℂ) :
    Carries (hankelPair (rowPoly L w) (size L)) (pack (relabel L w)) := by
  apply carries_hankel (row_monic L w) (row_degree L w)
  rw [← row_relabel]
  exact cyclic_record (relabel_valid hl w)

end FiniteHilbert.Segre.Collision
