import Mathlib.LinearAlgebra.Dual.Basis

/-! A nonsingular member identifies the remaining forms with operators. -/
noncomputable section
open Module
namespace FiniteHilbert.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
variable {B : U →ₗ[K] U →ₗ[K] W} {C : V →ₗ[K] V →ₗ[K] Z} {a : Dual K W} {b : Dual K Z}

def member (B : U →ₗ[K] U →ₗ[K] W) (a : Dual K W) : U →ₗ[K] Dual K U :=
  B.compr₂ a

theorem member_apply (x y : U) : member B a x y = a (B x y) := rfl

def Regular (B : U →ₗ[K] U →ₗ[K] W) (a : Dual K W) : Prop :=
  Function.Bijective (member B a)

def Regular.pairing (h : Regular B a) : U ≃ₗ[K] Dual K U :=
  LinearEquiv.ofBijective _ h

theorem Regular.pair (h : Regular B a) (x y : U) :
    h.pairing x y = a (B x y) := rfl

def ratio (h : Regular B a) (l : Dual K W) : End K U :=
  h.pairing.symm.toLinearMap.comp (member B l)

theorem ratio_spec (h : Regular B a) (l : Dual K W) (x y : U) :
    a (B (ratio h l x) y) = l (B x y) := by
  rw [← h.pair,ratio,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem Regular.ext (h : Regular B a) {x y : U}
    (he : ∀ z, a (B x z) = a (B y z)) : x = y :=
  h.pairing.injective (LinearMap.ext he)

theorem ratio_self (h : Regular B a) : ratio h a = 1 :=
  LinearMap.ext fun x ↦ h.ext (ratio_spec h a x)

theorem ratio_change {b' : Dual K W} (h : Regular B a) (h' : Regular B b') (l : Dual K W) :
    ratio h b' * ratio h' l = ratio h l := by
  refine LinearMap.ext fun x ↦ h.ext fun y ↦ ?_
  rw [End.mul_apply,ratio_spec,ratio_spec,ratio_spec]

theorem regular_iff (h : Regular B a) (l : Dual K W) :
    Regular B l ↔ Function.Bijective (ratio h l) := by
  change Function.Bijective (member B l) ↔ Function.Bijective (h.pairing.symm ∘ member B l)
  exact (Function.Bijective.of_comp_iff' h.pairing.symm.bijective _).symm

end FiniteHilbert.Congruence
