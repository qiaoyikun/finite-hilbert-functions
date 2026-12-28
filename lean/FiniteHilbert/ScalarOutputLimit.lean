import FiniteHilbert.IndependentMembers
import FiniteHilbert.SingularBlockTest

/-! Retain one nonsingular member as a dependent regular pair. -/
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
variable {b : ℕ}
variable {p : ℕ}

theorem scalar_pull (h : ¬ SingularPencil.Singular A) :
    ∃ g : End ℂ (Vec 2), ¬ SingularPencil.Singular (pull A LinearMap.id g) ∧
      ¬ Function.Surjective (pull A LinearMap.id g) := by
  rw [singular_iff_nullity] at h
  push_neg at h
  obtain ⟨l,_,hl⟩ := h
  let g := l.smulRight (ray 0)
  have he (x y : Vec n) : tensor (pull A LinearMap.id g) x y = l (tensor A x y) • ray 0 := by
    rw [tensor_pull]
    rfl
  refine ⟨g,fun hs ↦ ?_,fun hs ↦ ?_⟩
  · have hm : member (tensor (pull A LinearMap.id g)) first = member (tensor A) l := by
      refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
      rw [member_apply,he,map_smul,ray_first,smul_eq_mul,mul_one,member_apply]
    have := singular_iff_nullity.mp hs first first_ne
    rw [nullity,hm] at this
    exact hl.not_gt this
  have hd : (pull A LinearMap.id g).dualMap (atSlope 0) = 0 := by
    apply SymSq.hom_ext
    intro x y
    change atSlope 0 (tensor (pull A LinearMap.id g) x y) = 0
    rw [he,map_smul,atSlope_ray,sub_self,smul_zero]
  exact (surjective_iff.mp hs _ (slope_ne 0)).ne (nullity_full.mpr hd)

end FiniteHilbert.Segre.Kronecker
