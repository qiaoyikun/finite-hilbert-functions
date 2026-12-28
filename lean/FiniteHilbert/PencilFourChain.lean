import FiniteHilbert.GramArcs
import FiniteHilbert.PencilTwin
import FiniteHilbert.PencilFrames

/-! A polynomial pencil for the collisions of 31 and 22 to a single chain of length four. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

variable {c d : ℂ}

def fourA (c d : ℂ) : Gram ℂ := ⟨0,c*d,-d,1,-c-d,1,0,0,0,0⟩

def fourB (c d : ℂ) : Gram ℂ := ⟨0,0,0,0,c*d,-d,1,1,0,0⟩

def four (c d : ℂ) := pencil (fourA c d) (fourB c d)

def fourStep (c d : ℂ) (x : Vec 4) : Vec 4 :=
  ![x 1,x 2,x 3+c*x 2,d*x 3]

theorem four_regular : Regular (tensor (four c d)) first := by
  apply regular_of
  intro x hx
  have h₀ := hx ![0,0,0,1]
  have h₁ := hx ![0,0,1,0]
  have h₂ := hx ![0,1,0,0]
  have h₃ := hx ![1,0,0,0]
  simp [four,tensor_pencil,fourA,Gram.form] at h₀
  simp [four,tensor_pencil,fourA,Gram.form,h₀] at h₁
  simp [four,tensor_pencil,fourA,Gram.form,h₀,h₁] at h₂
  simp [four,tensor_pencil,fourA,Gram.form,h₀,h₁,h₂] at h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem four_ratio (x y : Vec 4) :
    tensor (four c d) (fourStep c d x) y 0 = tensor (four c d) x y 1 := by
  simp [four,tensor_pencil,fourA,fourB,fourStep,Gram.form]
  ring

theorem four_arc {c d : ℂ → ℂ} (hc : ScalarCurve c) (hd : ScalarCurve d) :
    Arc (fun t ↦ four (c t) (d t)) := by
  unfold four
  apply pencil_arc <;> constructor <;> simp only [fourA,fourB]
  all_goals
    repeat' first | assumption | apply ScalarCurve.const | apply ScalarCurve.mul |
      apply curve_sub | apply curve_neg

theorem four_frame {L : Blocks ℂ} {J : Vec 4 → Vec 4}
    (hj : Template L J) (E : Mat) (he : E.det ≠ 0)
    (hs : ∀ x, E *ᵥ J x = fourStep c d (E *ᵥ x)) :
    Fits (four c d) L := by
  refine hj.matrix four_regular E he fun x y ↦ ?_
  rw [hs,four_ratio]

theorem four_chain : Fits (four 0 0) [(0,4)] := by
  refine (chains4 0).fits four_regular fun x y ↦ ?_
  have he : chain4 0 x = fourStep 0 0 x := by simp [chain4,fourStep]
  rw [he,four_ratio]

end FiniteHilbert.Segre.Four
