import FiniteHilbert.WeightedProduct
import FiniteHilbert.FixedRecord
import FiniteHilbert.PresentedRatio

/-! Turn a weighted product form and its shift into an ordered pencil on standard coordinates. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}

def productPair (hp : p.Monic) (a : ℂ[X]) :
    AdjoinRoot p →ₗ[ℂ] AdjoinRoot p →ₗ[ℂ] Vec 2 :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![weighted hp a x y,weighted hp a (companionOp p x) y])
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)

theorem pair_eq (hp : p.Monic) (a : ℂ[X]) (x y : AdjoinRoot p) :
    productPair hp a x y = ![weighted hp a x y,weighted hp a (companionOp p x) y] := rfl

theorem pair_symm (hp : p.Monic) (a : ℂ[X]) (x y : AdjoinRoot p) :
    productPair hp a x y = productPair hp a y x := by
  rw [pair_eq,pair_eq,weighted_symm hp a x y,weighted_shift]

def display (hp : p.Monic) (a : ℂ[X]) (e : Vec n ≃ₗ[ℂ] AdjoinRoot p) :=
  lift ((productPair hp a).compl₁₂ e.toLinearMap e.toLinearMap)
    (fun x y ↦ pair_symm hp a (e x) (e y))

theorem display_eq (hp : p.Monic) (a : ℂ[X]) (e : Vec n ≃ₗ[ℂ] AdjoinRoot p) (x y) :
    tensor (display hp a e) x y = productPair hp a (e x) (e y) :=
  lift_mul ((productPair hp a).compl₁₂ e.toLinearMap e.toLinearMap)
    (fun x y ↦ pair_symm hp a (e x) (e y)) x y

theorem display_regular (hp : p.Monic) (h : IsUnit (AdjoinRoot.mk p a))
    (e : Vec n ≃ₗ[ℂ] AdjoinRoot p) : Regular (tensor (display hp a e)) first := by
  have hi : Function.Injective (member (tensor (display hp a e)) first) := by
    intro x y he
    apply e.injective
    apply weighted_injective hp h
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    have ht := DFunLike.congr_fun he w
    rw [member_apply,member_apply,display_eq,display_eq] at ht
    exact ht
  exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

theorem display_has (hp : p.Monic) (ha : IsUnit (AdjoinRoot.mk p a))
    (e : Vec n ≃ₗ[ℂ] AdjoinRoot p) (hl : Records (companionOp p) L) :
    SymSq.Fixed.Has (display hp a e) L := by
  letI := hp.finite_adjoinRoot
  have hd : size L = n := hl.dim.trans
    (e.symm.finrank_eq.trans (by simp [Vec]))
  refine ⟨display_regular hp ha e,ratio_records _ ⟨weighted hp a,e.toLinearMap,?_,?_⟩ hl hd⟩
  · intro x y
    rw [member_apply,display_eq]
    rfl
  intro x y
  rw [member_apply,display_eq]
  rfl

end FiniteHilbert.Segre.Compression
