import FiniteHilbert.PolynomialRoot

/-! Independent input changes for a symmetric system can be made equal. -/
open Polynomial Module
namespace FiniteHilbert.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (B : V →ₗ[K] V →ₗ[K] W)

/-- Polynomial maps, including square roots, preserve simultaneous self-adjointness. -/
theorem move_poly {T : End K V} (h : ∀ x y, B (T x) y = B x (T y)) (p : K[X]) :
    ∀ x y, B (aeval T p x) y = B x (aeval T p y) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x y
    rw [aeval_C]
    change B (a • x) y = B x (a • y)
    simp
  | add p q hp hq =>
    intro x y
    simp only [map_add,LinearMap.add_apply,hp,hq]
  | monomial n a ih =>
    intro x y
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,End.mul_apply,ih,h]
    have hc := congrArg (aeval T) (mul_comm (X : K[X]) (C a * X^n))
    rw [map_mul,map_mul (aeval T) (C a * X^n),aeval_X] at hc
    rw [← End.mul_apply,hc]

variable [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]

theorem symmetrize (hs : ∀ x y, B x y = B y x) (u v : U ≃ₗ[K] V)
    (h : ∀ x y, B (u x) (v y) = B (u y) (v x)) :
    ∃ g : U ≃ₗ[K] V, ∀ x y, B (u x) (v y) = B (g x) (g y) := by
  let T := u.symm.trans v
  have ht (x y) : B (T.toLinearMap x) y = B x (T.toLinearMap y) := by
    obtain ⟨x,rfl⟩ := u.surjective x
    obtain ⟨y,rfl⟩ := u.surjective y
    simp only [T,LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact (hs _ _).trans (h _ _).symm
  obtain ⟨S,hS,p,hp⟩ := auto_root T
  refine ⟨u.trans S,fun x y ↦ ?_⟩
  have hm := move_poly B ht p (u x) (S (u y))
  rw [← hp,LinearEquiv.coe_coe,hS] at hm
  simpa only [T,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hm.symm

end FiniteHilbert.Congruence
