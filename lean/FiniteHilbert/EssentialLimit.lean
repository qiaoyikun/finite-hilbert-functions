import FiniteHilbert.GramArcs
import FiniteHilbert.PencilTwin
import FiniteHilbert.ChainLabels
import FiniteHilbert.SegreLabels

/-! Loss of regularity without acquiring a common radical. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables
namespace FiniteHilbert.Segre.Four

open scoped Classical

open Matrix ScalarCurve

def toEssential (t : ℂ) := pencil ⟨0,1,0,0,0,0,0,t,0,1⟩ ⟨0,0,1,0,0,0,0,0,0,0⟩

theorem toEssential_arc : Arc toEssential := by
  unfold toEssential
  apply pencil_arc _ (Gram.stationary _)
  constructor <;> first | exact param | apply ScalarCurve.const

theorem toEssential_regular {t : ℂ} (ht : t ≠ 0) :
    Regular (tensor (toEssential t)) first := by
  apply regular_of
  intro x hx
  have h₀ := hx ![0,1,0,0]
  have h₁ := hx ![1,0,0,0]
  have h₂ := hx ![0,0,1,0]
  have h₃ := hx ![0,0,0,1]
  simp [toEssential,tensor_pencil,Gram.form,ht] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem toEssential_general {t : ℂ} (ht : t ≠ 0) :
    law (toEssential t) ∈ orbit (discrete 7) := by
  apply Fits.row (i := 7)
  refine (chains31 0 0).matrix (toEssential_regular ht)
    !![0,0,t,0; 1,0,0,0; 0,1,0,0; 0,0,0,1] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x y
  simp [toEssential,tensor_pencil,Gram.form,chain31,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem toEssential_special : toEssential 0 = model := by
  apply SymSq.hom_ext
  intro x y
  rw [← tensor_apply,← tensor_apply,tensor_model]
  simp [toEssential,tensor_pencil,Gram.form]

theorem seven_point : point ≤ discrete 7 :=
  toEssential_arc.zero (fun _ h ↦ toEssential_general h)
    (toEssential_special.symm ▸ representative)

theorem seven_D : singularPoint 0 ≤ discrete 7 := seven_point

end FiniteHilbert.Segre.Four
