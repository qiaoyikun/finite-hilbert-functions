import FiniteHilbert.ConjugateResidual

/-! The standard block is unchanged under entrywise field automorphisms. -/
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
open Parameters
attribute [local instance] RingHomInvPair.of_ringEquiv
variable (σ : ℂ ≃+* ℂ)

def twistProduct (f : U ≃ₛₗ[(σ : ℂ →+* ℂ)] U) (g : V ≃ₛₗ[(σ : ℂ →+* ℂ)] V) :
    (U × V) ≃ₛₗ[(σ : ℂ →+* ℂ)] U × V where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_add' x y := Prod.ext (map_add f x.1 y.1) (map_add g x.2 y.2)
  map_smul' _ _ := Prod.ext (LinearEquiv.map_smulₛₗ _ _ _) (LinearEquiv.map_smulₛₗ _ _ _)

def twistBlock (k : ℕ) : ChainSpace k ≃ₛₗ[(σ : ℂ →+* ℂ)] ChainSpace k :=
  twistProduct σ (twistProduct σ (twist σ (Fin k)) σ.toSemilinearEquiv)
    (twist σ (Fin k))

theorem twist_ray (n : ℕ) : twist σ _ (ray n) = ray n := by
  funext i
  fin_cases i <;> simp [ray]

theorem twist_cross (a b : Vec k) (c : ℂ) :
    twist σ _ (cross (nodes k) k b a c) =
      cross (nodes k) k (twist σ _ b) (twist σ _ a) (σ c) := by
  simp only [cross,map_sum,LinearEquiv.map_smulₛₗ,map_sub,nodes,twist_ray,twist_apply]
  rfl

theorem twist_block (x y : ChainSpace k) :
    twist σ _ (block k x y) = block k (twistBlock σ k x) (twistBlock σ k y) := by
  rw [block_apply,block_apply,chainValue,chainValue,map_add,twist_cross,twist_cross]
  rfl

end FiniteHilbert.Segre.Kronecker
