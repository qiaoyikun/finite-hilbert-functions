import FiniteHilbert.GramArcs
import FiniteHilbert.ChainLabels
import FiniteHilbert.PencilTwin

/-! Rebalancing a three-block and singleton into two length-two blocks. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

def balance (t : ℂ) :=
  pencil ⟨0,1,0,0,0,0,0,0,1,0⟩ ⟨0,0,0,0,0,t,1,0,0,0⟩

theorem balance_regular (t : ℂ) : Regular (tensor (balance t)) first := by
  refine hyper_regular fun x y ↦ ?_
  simp [balance,tensor_pencil,Gram.form,hyper,add_assoc]

theorem balance_arc : Arc balance := by
  unfold balance
  apply pencil_arc (Gram.stationary _)
  constructor <;> first | exact param | apply ScalarCurve.const

theorem balance_general {t : ℂ} (ht : t ≠ 0) :
    law (balance t) ∈ orbit (discrete 7) := by
  apply Fits.row (i := 7)
  refine (chains31 0 0).matrix (balance_regular t)
    !![2*t,0,0,0; 0,0,1,0; 0,1,0,1; 0,t,0,-t] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x y
  simp [balance,tensor_pencil,Gram.form,chain31,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem balance_special : law (balance 0) ∈ orbit (discrete 10) := by
  apply Fits.row (i := 10)
  refine (chains22 0 0).matrix (balance_regular 0)
    !![1,0,0,0; 0,0,0,1; 0,0,1,0; 0,1,0,0] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ]
  intro x y
  simp [balance,tensor_pencil,Gram.form,chain22,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem splitSeven : discrete 10 ≤ discrete 7 :=
  balance_arc.zero (fun _ h ↦ balance_general h) balance_special

end FiniteHilbert.Segre.Four
