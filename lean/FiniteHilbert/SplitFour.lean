import FiniteHilbert.TripleChain
import FiniteHilbert.ChainLabels

/-! Over the complex numbers an isotropic direction splits off a singleton from a four-block. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

open Complex

def breakFour (t : ℂ) :=
  pencil (triA 0 0 0) ⟨0,0,0,0,t,1,t*I,0,0,-t⟩

theorem breakFour_regular (t : ℂ) : Regular (tensor (breakFour t)) first := by
  have he : member (tensor (breakFour t)) first = member (tensor (tri 0 0 0 0)) first := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [member_apply,member_apply,breakFour,tri,tensor_pencil,tensor_pencil]
    rfl
  rw [Regular,he]
  exact tri_regular

theorem breakFour_arc : Arc breakFour := by
  unfold breakFour
  apply pencil_arc (Gram.stationary _)
  constructor <;> first | exact param | exact param.mul (const I) |
    exact curve_neg param | apply ScalarCurve.const

theorem breakFour_general {t : ℂ} (ht : t ≠ 0) :
    law (breakFour t) ∈ orbit (discrete 4) := by
  apply Fits.row (i := 4)
  refine (chains4 0).matrix (breakFour_regular t)
    !![t,1,0,0; 0,t,1,0; 0,0,0,1; 0,t*I,0,0] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x y
  simp [breakFour,tensor_pencil,Gram.form,triA,chain4,mulVec,dotProduct,Fin.sum_univ_four]
  ring_nf
  simp only [I_sq]
  ring

theorem three_one_model : law (tri 0 0 0 0) ∈ orbit (discrete 7) :=
  Fits.row (i := 7) (tri_chain 0 0)

theorem breakFour_special : law (breakFour 0) ∈ orbit (discrete 7) := by
  have he : breakFour 0 = tri 0 0 0 0 := by simp [breakFour,tri,triB]
  rw [he]
  exact three_one_model

theorem split47 : discrete 7 ≤ discrete 4 :=
  breakFour_arc.zero (fun _ h ↦ breakFour_general h) breakFour_special

end FiniteHilbert.Segre.Four
