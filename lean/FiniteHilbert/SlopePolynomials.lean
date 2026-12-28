import FiniteHilbert.SquaredCubic

/-! The cubic and the sextic over the specified ground field and their root sets. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}
open Polynomial

def cubicOver (a : K) : K[X] :=
  64 * C a * (1 - 9 * Polynomial.X)^2 + 27 * (1 + 3 * Polynomial.X)^3

def sexticOver (a : K) : K[X] := (cubicOver a).comp (Polynomial.X^2)

theorem eval_cubic (hr : r ∈ k) (z : ℂ) :
    aeval z (cubicOver (⟨r,hr⟩ : k)) = cubic r z := by
  simp [cubicOver,cubic,map_ofNat,show algebraMap k ℂ ⟨r,hr⟩ = r from rfl]

theorem eval_sextic (hr : r ∈ k) (z : ℂ) :
    aeval z (sexticOver (⟨r,hr⟩ : k)) = equation r z := by
  rw [sexticOver,aeval_comp,map_pow,aeval_X,eval_cubic]
  rfl

theorem cubic_ne (hr : r ∈ k) : cubicOver (⟨r,hr⟩ : k) ≠ 0 := by
  intro he
  have h := eval_cubic hr (1/9)
  rw [he,map_zero] at h
  norm_num [cubic] at h

theorem sextic_ne (hr : r ∈ k) : sexticOver (⟨r,hr⟩ : k) ≠ 0 := by
  intro he
  have h := eval_sextic hr (1/3)
  rw [he,map_zero] at h
  norm_num [equation,p,q] at h

set_option synthInstance.maxHeartbeats 80000 in
theorem cubic_roots (ht : t.val = some r) (hr : r ∈ k) :
    (cubicOver (⟨r,hr⟩ : k)).rootSet ℂ = squared t := by
  ext z
  rw [mem_rootSet_of_ne (cubic_ne hr),eval_cubic,cubic_iff ht]

set_option synthInstance.maxHeartbeats 80000 in
theorem sextic_roots (ht : t.val = some r) (hr : r ∈ k) :
    (sexticOver (⟨r,hr⟩ : k)).rootSet ℂ = (fun x ↦ x-1) '' fiber t := by
  ext z
  rw [mem_rootSet_of_ne (sextic_ne hr),eval_sextic,← finite_label,← ht]
  constructor
  · intro h
    exact ⟨z+1,h,add_sub_cancel_right _ _⟩
  rintro ⟨x,hx,rfl⟩
  rw [sub_add_cancel]
  exact hx

end FiniteHilbert.Segre.Four.Chart
