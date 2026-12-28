import FiniteHilbert.SquareReconstruction
import FiniteHilbert.SlopePolynomials

/-! Identify the generated intermediate fields and certify the splitting-field structures. -/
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

theorem adjoin_squares (ht : t.val = some r) (hn : r ≠ 0) (k : Subfield ℂ) :
    adjoin k (squared t) = slopeField k t := by
  refine le_antisymm (adjoin_le_iff.mpr (squared_subset k t)) ?_
  rw [slope_le,split_all]
  intro x hx
  exact squared_recover ht hn hx (subset_adjoin k (squared t))

theorem adjoin_centered (k : Subfield ℂ) (t : Parameter) :
    adjoin k ((fun x ↦ x-1) '' fiber t) = slopeField k t := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro _ ⟨x,hx,rfl⟩
    exact (slopeField k t).sub_mem (slope_mem k hx) (one_mem _)
  rw [slopeField,adjoin_le_iff]
  intro x hx
  let L := adjoin k ((fun x ↦ x-1) '' fiber t)
  have h : x-1 ∈ L := subset_adjoin _ _ ⟨x,hx,rfl⟩
  simpa only [sub_add_cancel] using L.add_mem h (one_mem L)

theorem cubic_splitting (ht : t.val = some r) (hr : r ∈ k) (hn : r ≠ 0) :
    IsSplittingField k (slopeField k t) (cubicOver (⟨r,hr⟩ : k)) := by
  rw [← adjoin_squares ht hn k,← cubic_roots ht hr]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)

theorem sextic_splitting (ht : t.val = some r) (hr : r ∈ k) :
    IsSplittingField k (slopeField k t) (sexticOver (⟨r,hr⟩ : k)) := by
  rw [← adjoin_centered k t,← sextic_roots ht hr]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)

end FiniteHilbert.Segre.Four.Chart
