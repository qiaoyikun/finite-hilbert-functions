import FiniteHilbert.KroneckerSum

/-! Adjoin a fixed symmetric pair by an affine map on multiplication laws. -/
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
variable {x y : Classes [1,n,2]} {Z : Projection n 2}

variable {Z' : Projection r 2} (e : Vec n ≃ₗ[ℂ] U × Vec r) (hf : ∀ a b, F a b = F b a)

def joinPair (H : Projection r 2) : Projection n 2 :=
  SymSq.lift ((orth F (tensor H)).compl₁₂ e.toLinearMap e.toLinearMap)
    (fun x y ↦ congrArg₂ (· + ·) (hf (e x).1 (e y).1) (tensor_symm H (e x).2 (e y).2))

theorem join_apply (H : Projection r 2) (x y : Vec n) :
    tensor (joinPair e hf H) x y = F (e x).1 (e y).1 + tensor H (e x).2 (e y).2 := by
  rw [tensor_apply,joinPair,SymSq.lift_mul]
  rfl

theorem join_congruent (H : Projection r 2) :
    Congruent (tensor (joinPair e hf H)) (orth F (tensor H)) :=
  ⟨e,join_apply e hf H⟩

def joinLaw (z : Law (r+2)) : Law (n+2) :=
  law (joinPair e hf 0) +
    restrictLaw ((LinearMap.snd ℂ U _).comp e.toLinearMap) (LinearMap.id : End ℂ (Vec 2)) z

theorem join_eq (H : Projection r 2) : joinLaw e hf (law H) = law (joinPair e hf H) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [joinLaw,restrict_eq,LinearMap.add_apply,LinearMap.add_apply,
    law_tensor,law_tensor,law_tensor,tensor_pull,join_apply,join_apply]
  simp only [tensor_apply,LinearMap.zero_apply,add_zero,LinearMap.id_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.snd_apply,map_add]

theorem join_poly (i : LawIndex (n+2)) :
    PolyOn lawCoordinates (fun z ↦ lawCoordinates (joinLaw e hf z) i) :=
  (PolyOn.const _ (lawCoordinates (law (joinPair e hf 0)) i)).add (restrict_poly _ _ i)

end FiniteHilbert.Segre.Kronecker
