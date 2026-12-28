import FiniteHilbert.PencilFourChain
import FiniteHilbert.ChainLabels

/-! The two ways of merging two roots to a single four-block. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

theorem four_three {t : ℂ} (ht : t ≠ 0) :
    Fits (four 0 t) [(0,3),(t,1)] := by
  refine four_frame (chains31 0 t)
    !![1,0,0,1; 0,1,0,t; 0,0,1,t^2; 0,0,0,t^3] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x
  funext i
  fin_cases i <;> simp [fourStep,chain31,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem four_two {t : ℂ} (ht : t ≠ 0) :
    Fits (four t t) [(0,2),(t,2)] := by
  refine four_frame (chains22 0 t)
    !![1,0,1,0; 0,1,t,1; 0,0,t^2,2*t; 0,0,0,t^2] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x
  funext i
  fin_cases i <;> simp [fourStep,chain22,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem four_model : law (four 0 0) ∈ orbit (discrete 4) :=
  Fits.row (i := 4) four_chain

theorem merge14 : discrete 4 ≤ discrete 1 :=
  (four_arc (const 0) param).zero (fun _ h ↦ (four_three h).row1 h.symm) four_model

theorem merge24 : discrete 4 ≤ discrete 2 :=
  (four_arc param param).zero (fun _ h ↦ (four_two h).row2 h.symm) four_model

end FiniteHilbert.Segre.Four
