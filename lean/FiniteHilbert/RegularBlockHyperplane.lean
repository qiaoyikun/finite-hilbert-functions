import FiniteHilbert.KroneckerNodeVectors

/-! Compress a single singular block by omitting its spare coordinate. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {l : Dual ℂ (Vec 2)}

def trim (k : ℕ) : (Vec k × Vec k) →ₗ[ℂ] ChainSpace k :=
  ((LinearMap.fst ℂ _ _).prod 0).prod (LinearMap.snd ℂ _ _)

def trimmed (k : ℕ) : PairMap (Vec k × Vec k) := (block k).compl₁₂ (trim k) (trim k)

theorem trimmed_apply (x y : Vec k × Vec k) :
    trimmed k x y = block k ((x.1,0),x.2) ((y.1,0),y.2) := rfl

theorem trim_first (k : ℕ) : Regular (trimmed k) first := by
  apply nullity_zero.mp
  rw [nullity,Submodule.finrank_eq_zero,ker_eq_bot']
  intro x hx
  rw [member_zero] at hx
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have he := hx (0,basisVector i)
    simp only [trimmed_apply,block_pair,leg_first,Pi.zero_apply,sub_zero,mul_zero,
      Finset.sum_const_zero,zero_add,coord_test] at he
    exact he
  have he := hx (basisVector i,0)
  simp only [trimmed_apply,block_pair,leg_first,Pi.zero_apply,sub_zero,zero_mul,
    Finset.sum_const_zero,add_zero] at he
  exact (coord_test x.2 i).symm.trans ((Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans he)

theorem trim_node (i : Fin k) : ¬ Regular (trimmed k) (atSlope (nodes k i)) := by
  intro h
  have hz : member (trimmed k) (atSlope (nodes k i)) (basisVector i,0) = 0 := by
    apply (member_zero _).mpr
    intro y
    exact (member_zero _).mp ((block_kernel (slope_ne _) ((basisVector i,0),0)).mpr
      ⟨rfl,leg_node i⟩) (trim k y)
  have he := h.1 (hz.trans (map_zero _).symm)
  have := congrArg (fun v : Vec k × Vec k ↦ v.1 i) he
  simp [basisVector] at this

end FiniteHilbert.Segre.Kronecker
