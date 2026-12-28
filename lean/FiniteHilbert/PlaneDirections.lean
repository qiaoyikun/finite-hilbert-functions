import FiniteHilbert.PlaneDerivative
import FiniteHilbert.EquationColumns

/-! Ten sample rows for the equation and the nine infinitesimal changes. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

open Flow

variable {R : Type} [Field R]

def axis (i : Fin 3) : Triple R :=
  (if i = 0 then 1 else 0,if i = 1 then 1 else 0,if i = 2 then 1 else 0)

def coordinate (x : Triple R) (i : Fin 3) : R :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

def direction (F : Triple R → R) (x : Triple R) : Slot 3 → R
  | none => F x
  | some (i,j) =>
    coordinate x j * (F (x+axis i) - F (x-axis i) - 2*F (axis i))/2

theorem coords_axis (i : Fin 3) : Conics.coords (basisVector i) = axis i := by
  change (basisVector i 0,basisVector i 1,basisVector i 2) = _
  fin_cases i <;> simp [basisVector,Pi.single_apply,axis]

theorem coords_component (x : Vec 3) (i : Fin 3) :
    coordinate (Conics.coords x) i = x i := by
  fin_cases i <;> rfl

theorem direction_entry (z : W relH) (x : V) (i j : Fin 3) :
    evaluate (motion relShape z (changeAt i j)) x =
      direction (evaluate z) x (some (i,j)) := by
  obtain ⟨y,rfl⟩ := Conics.coords.surjective x
  obtain ⟨p,rfl⟩ := (homogeneousEquiv relH).surjective z
  have he : motion relShape (homogeneousEquiv relH p) (changeAt i j) =
      homogeneousEquiv relH (induced relShape.degree (changeAt i j) p) := by
    change homogeneousEquiv relH
      (induced _ _ ((homogeneousEquiv relH).symm (homogeneousEquiv relH p))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [he,direction,coords_component,← coords_axis,← map_add,← map_sub]
  simp only [evaluate,LinearEquiv.symm_apply_apply,sample_form,induced_apply]
  exact central i j y p.property

theorem column_eval (z : W relH) (i : Slot 3) (x : V) :
    evaluate (column relShape z i) x = direction (evaluate z) x i := by
  rcases i with _ | ⟨i,j⟩
  · change evaluate (motion relShape z 0 + (1:ℂ) • z) x = evaluate z x
    rw [eval_add,eval_smul,map_zero,eval_zero,Pi.zero_apply,one_mul,zero_add]
  change evaluate (motion relShape z (changeAt i j) + (0:ℂ) • z) x = _
  rw [eval_add,eval_smul,zero_mul,add_zero,direction_entry]

end FiniteHilbert.TernaryCubic.Input
