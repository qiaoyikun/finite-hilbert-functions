import FiniteHilbert.SingleKroneckerBlock

/-! Recognize the standard block on an arbitrary finite-dimensional space. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem realize_pair [FiniteDimensional ℂ U] (hs : ∀ x y, F x y = F y x)
    (hd : finrank ℂ U = n) :
    ∃ A : Projection n 2, Congruent (tensor A) F := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Vec n) U (by simp [Vec,hd])
  let T := F.compl₁₂ e.toLinearMap e.toLinearMap
  have he (x y : Vec n) : T x y = T y x := hs _ _
  exact ⟨SymSq.lift T he,e,fun x y ↦ SymSq.lift_mul T he x y⟩

theorem intrinsic_block [FiniteDimensional ℂ U] (hs : ∀ x y, F x y = F y x)
    (hd : finrank ℂ U = 2*k+1) (hc : ConstantCorank F 1) :
    Congruent F (block k) := by
  obtain ⟨A,he⟩ := realize_pair hs hd
  obtain ⟨m,hm,ha⟩ := (corank_one_iff (A := A)).mp
    (fun l hl ↦ (he.nullity_eq l).trans (hc l hl))
  have : m = k := by omega
  subst m
  exact he.symm.trans ha

end FiniteHilbert.Segre.Kronecker
