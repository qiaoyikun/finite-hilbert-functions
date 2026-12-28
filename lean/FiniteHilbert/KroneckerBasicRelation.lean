import FiniteHilbert.KroneckerNodeVectors

/-! Exhibit the elementary relation on a block at the first k plus one nodes. -/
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

def basic (k : ℕ) : Fin (k+1) → ChainSpace k :=
  Fin.lastCases (motive := fun _ ↦ ChainSpace k) ((0,1),0)
    fun i ↦ ((basisVector i,0),0)

theorem basic_node (i : Fin k) :
    basic k i.castSucc = ((basisVector i,0),0) := Fin.lastCases_castSucc i

theorem basic_spare (k : ℕ) : basic k (Fin.last k) = ((0,1),0) := Fin.lastCases_last

theorem basic_relation (k : ℕ) : basic k ∈ relations (block k) (k+1) := by
  constructor
  · intro j
    refine (block_kernel (slope_ne _) _).mpr ?_
    cases j using Fin.lastCases with
    | last =>
      rw [basic_spare]
      exact ⟨rfl,leg_spare k⟩
    | cast i =>
      rw [basic_node]
      exact ⟨rfl,leg_node i⟩
  apply (block_kernel first_ne _).mpr
  rw [Fin.sum_univ_castSucc,basic_spare]
  simp only [Prod.snd_add,Prod.fst_add,Prod.snd_sum,Prod.fst_sum,basic_node,
    Finset.sum_const_zero,add_zero,true_and,map_add,map_sum,leg_basis]
  funext i
  rw [Pi.add_apply,Finset.sum_apply,leg_first]
  have hh : ∑ j, basisVector j i = 1 :=
    Fintype.sum_pi_single (α := fun _ : Fin k ↦ ℂ) i (fun _ ↦ 1)
  simp [hh]

theorem basic_expansion (a : Vec k) (c : ℂ) :
    ((a,c),(0 : Vec k)) =
      (∑ i : Fin k, a i • basic k i.castSucc) + c • basic k (Fin.last k) := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,basic_node,basic_spare,
        smul_zero,add_zero,Parameters.sum_basis]
    simp only [Prod.fst_add,Prod.fst_sum,Prod.snd_add,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      basic_node,basic_spare,smul_zero,Finset.sum_const_zero,zero_add,smul_eq_mul,mul_one,mul_zero]
  simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,basic_node,basic_spare,smul_zero,
    Finset.sum_const_zero,add_zero]

end FiniteHilbert.Segre.Kronecker
