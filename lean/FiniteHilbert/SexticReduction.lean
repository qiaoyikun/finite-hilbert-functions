import FiniteHilbert.FrameReduction
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic

/-! Two six-point certificates modulo 29. The choice of 12 for the
image of the imaginary unit gives two rigid lists in the residue field. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {k L : Subfield ℂ}
open Complex

namespace Six

abbrev G := Zsqrtd (-1)

def embed : G →+* ℂ :=
  Zsqrtd.lift ⟨I,by simpa only [Int.cast_neg,Int.cast_one] using I_mul_I⟩

def reduce : G →+* ZMod 29 :=
  Zsqrtd.lift ⟨12,by decide +kernel⟩

theorem faithful : Function.Injective embed :=
  Zsqrtd.lift_injective _ (fun n ↦ ne_of_lt (lt_of_lt_of_le (by norm_num) (mul_self_nonneg n)))

def a : Fin 6 → G := ![⟨0,1⟩,⟨0,-1⟩,⟨-1,1⟩,⟨-1,-1⟩,⟨2,2⟩,⟨2,-2⟩]
def b : Fin 6 → G := ![⟨0,4⟩,⟨0,-4⟩,⟨-4,4⟩,⟨2,-2⟩,⟨8,8⟩,⟨-1,-1⟩]

def ordinary : Vec 6 := embed ∘ a
def opposite : Vec 6 := fun i ↦ embed (b i) / 4

theorem first_reduction : reduce ∘ a = ![12,17,11,16,26,7] := by
  funext i
  fin_cases i <;> decide +kernel

theorem second_reduction : reduce ∘ b = ![19,10,15,7,17,16] := by
  funext i
  fin_cases i <;> decide +kernel

theorem first_frame : UniqueFrame (reduce ∘ a) 0 1 2 := by
  rw [first_reduction]
  unfold UniqueFrame Triple Cross num
  decide +kernel

theorem second_frame : UniqueFrame (reduce ∘ b) 0 1 2 := by
  rw [second_reduction]
  unfold UniqueFrame Triple Cross num
  decide +kernel

theorem certificate {u : Vec 6} {x : Fin 6 → G}
    (ht : UniqueFrame (reduce ∘ x) 0 1 2) (hi : Function.Injective (reduce ∘ x))
    (hv : u ∈ images (embed ∘ x)) :
    Function.Injective u ∧ TrivialSymmetry u := by
  refine ⟨fun i j he ↦ ?_,ht.rigid faithful reduce hv hi (by unfold Triple; decide)⟩
  exact hi (congrArg reduce (faithful ((images.blocks hv i j).mpr he)))

theorem first_rigid : Function.Injective ordinary ∧ TrivialSymmetry ordinary := by
  apply certificate first_frame _ (images.refl _)
  rw [first_reduction]
  unfold Function.Injective
  decide +kernel

theorem second_rigid : Function.Injective opposite ∧ TrivialSymmetry opposite := by
  refine certificate second_frame ?_ ?_
  · rw [second_reduction]
    unfold Function.Injective
    decide +kernel
  apply (descent (RingHom.id ℂ) (embed ∘ b) opposite).mpr
  apply Mobius.affine (0 : ℂ) (4 : ℂ)⁻¹ (by norm_num)
  intro i
  simp [opposite,div_eq_mul_inv,mul_comm]

end Six

end FiniteHilbert.BinaryForms.Ordered
