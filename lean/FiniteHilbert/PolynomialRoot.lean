import FiniteHilbert.SquareModulo
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! An invertible linear map has a polynomial square root. -/
open Polynomial Module
namespace FiniteHilbert.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]

theorem polynomial_root (T : V ≃ₗ[K] V) :
    ∃ p : K[X], aeval T.toLinearMap p ^ 2 = T.toLinearMap := by
  have h := T.isUnit_det'.ne_zero
  rw [LinearMap.det_eq_sign_charpoly_coeff,coeff_zero_eq_eval_zero] at h
  obtain ⟨p,q,hq⟩ := square_mod _ (right_ne_zero_of_mul h)
  have he := congrArg (aeval T.toLinearMap) hq
  rw [map_sub,map_pow,aeval_X,map_mul,LinearMap.aeval_self_charpoly,zero_mul,sub_eq_zero] at he
  exact ⟨p,he⟩

theorem auto_root (T : V ≃ₗ[K] V) :
    ∃ S : V ≃ₗ[K] V, (∀ x, S (S x) = T x) ∧ ∃ p : K[X], S.toLinearMap = aeval T.toLinearMap p := by
  obtain ⟨p,hp⟩ := polynomial_root T
  let S := aeval T.toLinearMap p
  have he : S ∘ S = T := by
    rw [sq] at hp
    exact congrArg (fun f : End K V ↦ ⇑f) hp
  have hb : Function.Bijective (S ∘ S) := he.symm ▸ T.bijective
  exact ⟨LinearEquiv.ofBijective S ⟨hb.1.of_comp,hb.2.of_comp⟩,congrFun he,p,rfl⟩

end FiniteHilbert.Congruence
