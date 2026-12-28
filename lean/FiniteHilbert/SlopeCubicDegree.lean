import FiniteHilbert.SlopeParity

/-! The cubic detects the factor three in the degree of the required extension. -/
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

theorem centered_adjoin (k : Subfield ℂ) (h : x ∈ fiber t) :
    adjoin k {x-1} = slopeField k t := by
  refine le_antisymm (adjoin_simple_le_iff.mpr
    ((slopeField k t).sub_mem (slope_mem k h) (one_mem _))) ?_
  rw [← single_slope k h,adjoin_simple_le_iff]
  let L := adjoin k {x-1}
  simpa only [sub_add_cancel] using L.add_mem (mem_adjoin_simple_self k (x-1)) (one_mem L)

theorem root_degree (ht : t.val = some r) (h : HasCubicRoot k r) :
    degree k t = 1 ∨ degree k t = 2 := by
  obtain ⟨_,⟨x,hx,rfl⟩,hs⟩ := (root_iff ht).mp h
  rw [degree,← centered_adjoin k hx,square_degree (x := x-1) hs]
  split <;> simp

theorem root_of_two (ht : t.val = some r) (hr : r ∈ k) (h : degree k t = 2) :
    HasCubicRoot k r := by
  rw [root_iff ht]
  exact (squared_stable (parameter_mem ht hr)).prime_point (squared_finite t)
    (squared_subset k t) (by rw [← degree,h]; decide)
      (by rw [← degree,h]; exact squared_odd t)

theorem root_degree_iff (ht : t.val = some r) (hr : r ∈ k) :
    HasCubicRoot k r ↔ degree k t = 1 ∨ degree k t = 2 := by
  refine ⟨root_degree ht,?_⟩
  rintro (h|h)
  · exact ((split_two ht).mp (degree_one.mp h)).2
  exact root_of_two ht hr h

end FiniteHilbert.Segre.Four.Chart
