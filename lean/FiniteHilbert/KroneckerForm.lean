import FiniteHilbert.SingularDecomposition

/-! Define the ordered singular block on its own coordinate space. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

abbrev PairMap (U : Type*) [AddCommGroup U] [Module ℂ U] :=
  U →ₗ[ℂ] U →ₗ[ℂ] Vec 2

def halfBlock (k : ℕ) : PairMap (ChainSpace k) :=
  let F := LinearMap.fst ℂ (Vec k × ℂ) (Vec k)
  let G := LinearMap.snd ℂ (Vec k × ℂ) (Vec k)
  let a := (LinearMap.fst ℂ (Vec k) ℂ).comp F
  let c := (LinearMap.snd ℂ (Vec k) ℂ).comp F
  (combine fun i ↦ ((LinearMap.proj i).comp a).smulRight (ray (nodes k i)) -
    c.smulRight (ray k)).comp G

theorem half_apply (x y : ChainSpace k) :
    halfBlock k x y = cross (nodes k) k x.2 y.1.1 y.1.2 := by
  simp only [halfBlock,LinearMap.comp_apply,combine,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,LinearMap.fst_apply,LinearMap.snd_apply,cross]

def block (k : ℕ) : PairMap (ChainSpace k) := halfBlock k + (halfBlock k).flip

theorem block_apply (x y : ChainSpace k) :
    block k x y = chainValue (nodes k) k x y := by
  simp only [block,LinearMap.add_apply,LinearMap.flip_apply,half_apply,chainValue]

theorem block_symm (x y : ChainSpace k) : block k x y = block k y x := by
  simp only [block_apply,chainValue,add_comm]

theorem block_zero (x y : ChainSpace 0) : block 0 x y = 0 := by
  simp [block_apply,chainValue,cross]

end FiniteHilbert.Segre.Kronecker
