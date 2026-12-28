import FiniteHilbert.TripleEigenvalue
import FiniteHilbert.PencilFixedOrder
import FiniteHilbert.PencilActive
import FiniteHilbert.PencilDimensions
import FiniteHilbert.AdjoinDimensions

/-! The fixed dimensions are forced by strict increase and three bounds. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.OrbitParam
namespace FiniteHilbert.Segre.Four
open Presentation SingularPencil.FourVariables

def fixedDim : Fin 21 → ℕ := ![15,14,14,14,13,13,13,12,12,11,11,10,11,11,10,9,9,8,7,6,5]

theorem adjoined_dim (i : Fin 8) :
    fiberDimension (fixed (sing i.succ)) = fixedDim (sing i.succ) := by
  have he : fixed (sing i.succ) = old i := by
    rw [fixed_sing]
    change label i.succ = _
    rw [label,Fin.cons_succ]
  have h := adjoin_dimension (m := 4) (by decide) (by decide) (by decide)
    (Pencils.outputDiagram (Fixed.pencils.enum i))
  change fiberDimension (old i) = fiberDimension (Row.f9zero.iso (Fixed.pencils.enum i)) +
    (4 - 3) * Pencils.active i at h
  rw [he,h,Pencils.output_dimensions,show 4 - 3 = 1 by decide,one_mul,Pencils.active_eq]
  clear he h
  revert i
  decide

set_option maxHeartbeats 1660000 in
theorem dimensions_forced (f : Fin 21 → ℕ)
    (edge : ∀ i j, j ∈ coreOrder.children i → f j < f i)
    (h₀ : f 0 ≤ 15) (h₉ : f 9 ≤ 11)
    (h : ∀ i : Fin 8, f (sing i.succ) = fixedDim (sing i.succ)) (i : Fin 21) :
    f i = fixedDim i := by
  have h₁₄ : f 14 = 10 := h 1
  have h₁₅ : f 15 = 9 := h 2
  have e0_1 := edge 0 1 (by decide)
  have e0_2 := edge 0 2 (by decide)
  have e0_3 := edge 0 3 (by decide)
  have e1_4 := edge 1 4 (by decide)
  have e1_5 := edge 1 5 (by decide)
  have e2_6 := edge 2 6 (by decide)
  have e3_5 := edge 3 5 (by decide)
  have e4_7 := edge 4 7 (by decide)
  have e5_7 := edge 5 7 (by decide)
  have e6_8 := edge 6 8 (by decide)
  have e7_10 := edge 7 10 (by decide)
  have e7_12 := edge 7 12 (by decide)
  have e8_10 := edge 8 10 (by decide)
  have e9_11 := edge 9 11 (by decide)
  have e10_11 := edge 10 11 (by decide)
  have e11_15 := edge 11 15 (by decide)
  have e12_14 := edge 12 14 (by decide)
  fin_cases i
  · change f 0 = 15
    omega
  · change f 1 = 14
    omega
  · change f 2 = 14
    omega
  · change f 3 = 14
    omega
  · change f 4 = 13
    omega
  · change f 5 = 13
    omega
  · change f 6 = 13
    omega
  · change f 7 = 12
    omega
  · change f 8 = 12
    omega
  · change f 9 = 11
    omega
  · change f 10 = 11
    omega
  · change f 11 = 10
    omega
  · change f 12 = 11
    omega
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7

theorem fixed_dimension (i : Fin 21) : fiberDimension (fixed i) = fixedDim i := by
  refine dimensions_forced (fun j ↦ fiberDimension (fixed j)) ?_ ?_ ?_ adjoined_dim i
  · exact fun j k h ↦ fiberDimension_strictMono _ ((fixed_arrow j k).mpr h).lt
  · exact Nat.le_of_lt_succ (presentation_lt (by decide) _)
  change fiberDimension (fixed (reg 9)) ≤ 11
  rw [fixed_reg]
  exact nine_bound

end FiniteHilbert.Segre.Four
