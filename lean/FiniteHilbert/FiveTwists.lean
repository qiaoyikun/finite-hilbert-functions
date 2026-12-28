import FiniteHilbert.FiveDiagram
import FiniteHilbert.LongScalarDescent

/-! The parameter of the moving family is the only arithmetic datum. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}

variable (he : 5 < e)

open FiniteHilbert.Parameters FiniteHilbert.Descent


def Label.value : Label → ℂ
  | .family (some t) => t
  | _ => 0

def Label.move (σ : ℂ ≃+* ℂ) : Label → Label
  | .family t => .family (t.map σ)
  | v => v

theorem Label.move_eq (σ : ℂ ≃+* ℂ) (v : Label) :
    v.move σ = v ↔ σ v.value = v.value := by
  cases v with
  | family t => cases t <;> simp [move,value]
  | _ => simp [move,value]

theorem map_form (σ : ℂ ≃+* ℂ) (t : Option ℂ) :
    (form t).map σ.toRingHom = form (t.map σ) := by
  cases t with
  | none => simp [form,cubic,linear,constant]
  | some t =>
    by_cases h : t = 0
    · simp [h,form,cubic,linear,constant]
    simp [form,cubic,linear,constant,h,σ.map_ne_zero_iff,map_ofNat]

theorem twist (σ : ℂ ≃+* ℂ) (v : Label) :
    twistOrder σ _ (v.point he) = (v.move σ).point he := by
  cases v with
  | zero => exact twist_origin _ _ σ
  | power j => exact twist_mono _ he σ j.val
  | quad =>
    have h : σ ∘ pair 2 1 = pair 2 1 := by
      funext i
      simp [pair,apply_ite σ]
    rw [Label.point,Q,twist_algebra,h]
    rfl
  | family t =>
    rw [Label.point,R,twist_polynomial,map_form]
    rfl

theorem fixed (σ : ℂ ≃+* ℂ) (v : Label) :
    twistOrder σ _ (v.point he) = v.point he ↔ σ v.value = v.value := by
  rw [twist,(Label.injective he).eq_iff,Label.move_eq]

end FiniteHilbert.LongScalar.Five
