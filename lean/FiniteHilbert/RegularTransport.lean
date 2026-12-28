import FiniteHilbert.RegularSystems
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Fixing the output transformation reduces equivalence to simultaneous similarity. -/
noncomputable section
open Module
namespace FiniteHilbert.Congruence

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
variable {B : U →ₗ[K] U →ₗ[K] W} {C : V →ₗ[K] V →ₗ[K] Z} {a : Dual K W} {b : Dual K Z}

def Transports (w : W ≃ₗ[K] Z) (u v : U ≃ₗ[K] V)
    (B : U →ₗ[K] U →ₗ[K] W) (C : V →ₗ[K] V →ₗ[K] Z) : Prop :=
  ∀ x y, w (B x y) = C (u x) (v y)

def Intertwines {w : W ≃ₗ[K] Z} (h : Regular B (w.dualMap b)) (k : Regular C b)
    (u : U ≃ₗ[K] V) : Prop :=
  ∀ (l : Dual K Z) (x : U), u (ratio h (w.dualMap l) x) = ratio k l (u x)

variable {w : W ≃ₗ[K] Z} {u v : U ≃ₗ[K] V}

theorem Transports.regular (ht : Transports w u v B C) (k : Regular C b) :
    Regular B (w.dualMap b) := by
  have he : ⇑(member B (w.dualMap b)) = v.dualMap ∘ member C b ∘ u := by
    funext x
    apply LinearMap.ext
    intro y
    change b (w (B x y)) = b (C (u x) (v y))
    rw [ht x y]
  unfold Regular
  rw [he]
  exact v.dualMap.bijective.comp (Function.Bijective.comp k u.bijective)

theorem Transports.similar (ht : Transports w u v B C) (k : Regular C b) :
    Intertwines (ht.regular k) k u := by
  intro l x
  apply k.ext
  intro z
  obtain ⟨y,rfl⟩ := v.surjective z
  rw [ratio_spec,← ht,← ht]
  exact ratio_spec (ht.regular k) (w.dualMap l) x y

def partner (h : Regular B (w.dualMap b)) (k : Regular C b) (u : U ≃ₗ[K] V) :
    U ≃ₗ[K] V :=
  (h.pairing.trans u.dualMap.symm).trans k.pairing.symm

theorem partner_pair (h : Regular B (w.dualMap b)) (k : Regular C b)
    (u : U ≃ₗ[K] V) (x y : U) :
    b (C (partner h k u y) (u x)) = b (w (B y x)) := by
  rw [← k.pair,partner,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply,← LinearEquiv.dualMap_apply,u.dualMap.apply_symm_apply]
  rfl

theorem Intertwines.transports (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x)
    {h : Regular B (w.dualMap b)} {k : Regular C b} (hi : Intertwines h k u) :
    Transports w u (partner h k u) B C := by
  intro x y
  apply (Free.chooseBasis K Z).eval_injective
  refine LinearMap.ext fun l ↦ ?_
  change l (w (B x y)) = l (C (u x) (partner h k u y))
  rw [← ratio_spec k l,← hi,hs',partner_pair,hs y _]
  exact (ratio_spec h (w.dualMap l) x y).symm

end FiniteHilbert.Congruence
