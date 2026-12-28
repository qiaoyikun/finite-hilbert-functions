import FiniteHilbert.EquivalentPairs

/-! Apply the regular chart and the scalar test even to dependent regular pairs. -/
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

theorem first_row (hl : l ≠ 0) : ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2, w.dualMap first = l := by
  have hn : l ![1,0] ≠ 0 ∨ l ![0,1] ≠ 0 := by
    by_contra! he
    exact hl (LinearMap.ext fun z ↦ by rw [SingularPencil.expand_pair,he.1,he.2]; simp)
  obtain ⟨w,hw⟩ := complete_row hn
  refine ⟨w,LinearMap.ext fun z ↦ ?_⟩
  change w z 0 = l z
  rw [hw,SingularPencil.expand_pair l z,mul_comm,mul_comm (l ![0,1])]

theorem pair_chart (ha : ¬ SingularPencil.Singular A) :
    ∃ B : Projection n 2, Equivalent (tensor A) (tensor B) ∧ Regular (tensor B) first := by
  rw [singular_iff_nullity] at ha
  push_neg at ha
  obtain ⟨l,hl,hz⟩ := ha
  obtain ⟨w,hw⟩ := first_row hl
  refine ⟨change w A,.change w A,nullity_zero.mp ?_⟩
  rw [tensor_change,output_nullity,hw]
  exact Nat.eq_zero_of_le_zero hz

theorem scalar_chart (ha : ¬ SingularPencil.Singular A) (hs : ¬ Function.Surjective A) :
    ∃ (B : Projection n 2) (h : Regular (tensor B) first),
      Equivalent (tensor A) (tensor B) ∧ ∃ a : ℂ, op h = a • 1 := by
  obtain ⟨B,hb,h⟩ := pair_chart ha
  refine ⟨B,h,hb,?_⟩
  have hn := mt (onto_iff h).mpr (mt hb.symm.independent hs)
  push_neg at hn
  exact hn

end FiniteHilbert.Segre.Kronecker
