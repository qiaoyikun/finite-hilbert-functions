import FiniteHilbert.BalancedCongruence
import FiniteHilbert.GenericRowDefects

/-! Put an entire affine space of pencils into the ordered orbit closure. -/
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
variable {b : ℕ}
variable {p : ℕ}
variable {T E : Submodule ℂ (Vec n)}
open Filter

theorem balanced_line (h : Compression.Decomposition A L H) (hl : BalancedAt L k)
    (he : SameRestriction A Z) :
    ∀ᶠ t : ℂ in cofinite, Congruent (tensor (A + t • (Z-A))) (tensor A) := by
  have hb := curve_defects (f := fun t ↦ A + t • (Z-A))
    (Pencils.law_curve _ _) 0 ((n+1)/2)
  simp only [zero_smul,add_zero] at hb
  refine hb.mono fun t ht ↦ balanced_congruence h hl ?_ ht
  intro x hx y hy
  have hh := he x hx y hy
  simp only [tensor_apply] at hh ⊢
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,hh,sub_self,
    smul_zero,add_zero]

theorem balanced_limit (h : Compression.Decomposition A L H) (hl : BalancedAt L k)
    (he : SameRestriction A Z) : SymSq.Fixed.Limit A Z := by
  have hc := closure_of_curve (S := SymSq.Fixed.inputOrbit A) (Pencils.law_curve A (Z-A))
    ((balanced_line h hl he).mono fun _ ht ↦ by
      obtain ⟨e,he⟩ := ht
      exact SymSq.Fixed.of_congruent e he) 1
  simpa only [one_smul,add_sub_cancel] using hc

end FiniteHilbert.Segre.Kronecker
