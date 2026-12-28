import FiniteHilbert.GramArcs
import FiniteHilbert.ChainLabels
import FiniteHilbert.PencilTwin

/-! Replacing a length-three block by a pair and a singleton at the same root. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

def breakThree (t : ℂ) := pencil ⟨0,1,0,0,0,0,0,1,0,1⟩ ⟨0,0,0,0,1,t,0,0,0,1⟩

theorem breakThree_regular (t : ℂ) : Regular (tensor (breakThree t)) first := by
  apply regular_of
  intro x hx
  have h₀ := hx ![0,1,0,0]
  have h₁ := hx ![1,0,0,0]
  have h₂ := hx ![0,0,1,0]
  have h₃ := hx ![0,0,0,1]
  simp [breakThree,tensor_pencil,Gram.form] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem breakThree_arc : Arc breakThree := by
  unfold breakThree
  apply pencil_arc (Gram.stationary _)
  constructor <;> first | exact param | apply ScalarCurve.const

theorem breakThree_general {t : ℂ} (ht : t ≠ 0) :
    law (breakThree t) ∈ orbit (discrete 1) := by
  apply Fits.row (i := 1)
  refine (chains31 0 1).matrix (breakThree_regular t)
    !![t^2,1,0,0; 0,0,1,0; 0,t,0,0; 0,0,0,1] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x y
  simp [breakThree,tensor_pencil,Gram.form,chain31,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem breakThree_special : law (breakThree 0) ∈ orbit (discrete 5) := by
  apply Fits.row (i := 5)
  refine (chains211 0 0 1).fits (breakThree_regular 0) ?_
  intro x y
  simp [breakThree,tensor_pencil,Gram.form,chain211]

theorem split15 : discrete 5 ≤ discrete 1 :=
  breakThree_arc.zero (fun _ h ↦ breakThree_general h) breakThree_special

end FiniteHilbert.Segre.Four
