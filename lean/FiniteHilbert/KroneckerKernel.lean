import FiniteHilbert.KroneckerMember

/-! Separate the two coordinate factors in the kernel of a projective member. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem cross_leg (b : Vec k) (p : Vec k × ℂ) :
    l (cross (nodes k) k b p.1 p.2) = ∑ i, b i * leg k l p i := by
  simp only [cross,map_sum,map_smul,map_sub,smul_eq_mul,leg_apply]

theorem block_pair (x y : ChainSpace k) :
    l (block k x y) = (∑ i, x.2 i * leg k l y.1 i) + (∑ i, y.2 i * leg k l x.1 i) := by
  rw [block_apply,chainValue,map_add,cross_leg,cross_leg]

theorem coord_test (v : Vec k) (i : Fin k) :
    ∑ j, basisVector i j * v j = v i := by
  rw [Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hj
    simp [basisVector,Pi.single_apply,hj]
  simp

theorem block_kernel (hl : l ≠ 0) (x : ChainSpace k) :
    member (block k) l x = 0 ↔ x.2 = 0 ∧ leg k l x.1 = 0 := by
  constructor
  · intro hm
    have hh (y) := DFunLike.congr_fun hm y
    simp only [member_apply,block_pair,LinearMap.zero_apply] at hh
    constructor
    · funext i
      obtain ⟨p,hp⟩ := leg_onto k hl (basisVector i)
      have he := hh (p,0)
      simp only [hp,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at he
      exact (coord_test x.2 i).symm.trans
        ((Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans he)
    funext i
    have he := hh (0,basisVector i)
    simpa only [map_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,
      coord_test] using he
  rintro ⟨hb,ha⟩
  refine LinearMap.ext fun y ↦ ?_
  simp only [member_apply,block_pair,hb,ha,Pi.zero_apply,zero_mul,mul_zero,
    Finset.sum_const_zero,add_zero,LinearMap.zero_apply]

end FiniteHilbert.Segre.Kronecker
