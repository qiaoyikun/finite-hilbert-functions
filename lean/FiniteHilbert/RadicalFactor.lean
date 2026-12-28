import FiniteHilbert.SquareRestriction

/-! Drop a line in the radical of a restricted pair by a linear pullback. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {m r s : ℕ} {R : Projection s 2}
variable {Y : Submodule ℂ (Vec s)} {w : Y} {g : Dual ℂ Y}

set_option maxHeartbeats 600000 in
theorem radical_factor (hw : ∀ y : Y, tensor R w.val y.val = 0)
    (hg : g w = 1) (e : Vec m ≃ₗ[ℂ] Y) (d : Vec r ≃ₗ[ℂ] ker g) :
    Cut (pull R (Y.subtype.comp ((ker g).subtype.comp d.toLinearMap)) LinearMap.id)
      (pull R (Y.subtype.comp e.toLinearMap) LinearMap.id) := by
  let p : End ℂ Y := LinearMap.id - g.smulRight w
  have hp (y) : p y ∈ ker g := by
    change g (y - g y • w) = 0
    rw [map_sub,map_smul,hg,smul_eq_mul,mul_one,sub_self]
  let f := d.symm.toLinearMap.comp ((p.codRestrict _ hp).comp e.toLinearMap)
  let a := Y.subtype.comp ((ker g).subtype.comp d.toLinearMap)
  have hf (x) : a (f x) = (p (e x)).val := by
    change (d (d.symm ((p.codRestrict _ hp) (e x)))).val.val = _
    rw [d.apply_symm_apply]
    rfl
  have he (x y : Y) : tensor R (p x).val y.val = tensor R x.val y.val := by
    have hpx : (p x).val = x.val - g x • w.val := rfl
    rw [hpx]
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hw,smul_zero,sub_zero]
  have ht : pull (pull R a LinearMap.id) f LinearMap.id =
      pull R (Y.subtype.comp e.toLinearMap) LinearMap.id := by
    apply SymSq.hom_ext
    intro x y
    rw [← tensor_apply,← tensor_apply,tensor_pull,tensor_pull,tensor_pull,
      LinearMap.id_apply,LinearMap.id_apply,LinearMap.id_apply,hf,hf,he,tensor_symm,he,tensor_symm]
    rfl
  change Cut (pull R a LinearMap.id) _
  exact (congrArg (Cut (pull R a LinearMap.id)) ht).mp (Cut.of_pull _ f)

end FiniteHilbert.Segre.Kronecker
