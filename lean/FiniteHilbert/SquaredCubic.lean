import FiniteHilbert.SlopeSquares
import FiniteHilbert.SlopeEquation

/-! The cubic for the centred squares and its rational root test. -/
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

def cubic (r s : K) := 64*r*(1-9*s)^2 + 27*(1+3*s)^3

def HasCubicRoot (k : Subfield ℂ) (r : ℂ) : Prop := ∃ s ∈ k, cubic r s = 0

theorem cubic_iff (ht : t.val = some r) : cubic r z = 0 ↔ z ∈ squared t := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    exact ⟨y+1,((finite_label _ _).mpr h).trans ht.symm,by simp⟩
  rintro ⟨x,hx,rfl⟩
  apply (finite_label (x-1) r).mp
  rw [sub_add_cancel,← ht]
  exact hx

theorem root_iff (ht : t.val = some r) :
    HasCubicRoot k r ↔ ∃ z ∈ squared t, z ∈ k := by
  simp only [HasCubicRoot,cubic_iff ht,and_comm]

theorem squared_odd (t : Parameter) : ¬ 2 ∣ (squared t).ncard := by
  rw [squared_count]
  split <;> decide

end FiniteHilbert.Segre.Four.Chart
