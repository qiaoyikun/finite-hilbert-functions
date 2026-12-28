import FiniteHilbert.GramArcs
import FiniteHilbert.PencilTwin
import FiniteHilbert.PencilFrames

/-! Moving three eigenvalues together in a first pairing of constant determinant. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

variable {a b c d : ℂ}

def triA (a b c : ℂ) : Gram ℂ :=
  ⟨(a-b)*(a-c),a-c,1,0,1,0,0,0,0,1⟩

def triB (a b c d : ℂ) : Gram ℂ :=
  ⟨a*(a-b)*(a-c),a*(a-c),a,0,a-c+b,1,0,0,0,d⟩

def tri (a b c d : ℂ) := pencil (triA a b c) (triB a b c d)

def triStep (a b c d : ℂ) (x : Vec 4) : Vec 4 :=
  ![x 1+a*x 0,x 2+b*x 1,c*x 2,d*x 3]

theorem tri_regular : Regular (tensor (tri a b c d)) first := by
  apply regular_of
  intro x hx
  have h₀ := hx ![0,0,1,0]
  have h₁ := hx ![0,1,0,0]
  have h₂ := hx ![1,0,0,0]
  have h₃ := hx ![0,0,0,1]
  simp [tri,tensor_pencil,triA,Gram.form] at h₀ h₃
  simp [tri,tensor_pencil,triA,Gram.form,h₀] at h₁
  simp [tri,tensor_pencil,triA,Gram.form,h₀,h₁] at h₂
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem tri_ratio (x y : Vec 4) :
    tensor (tri a b c d) (triStep a b c d x) y 0 = tensor (tri a b c d) x y 1 := by
  simp [tri,tensor_pencil,triA,triB,triStep,Gram.form]
  ring

theorem tri_arc {a b c d : ℂ → ℂ} (ha : ScalarCurve a) (hb : ScalarCurve b)
    (hc : ScalarCurve c) (hd : ScalarCurve d) :
    Arc (fun t ↦ tri (a t) (b t) (c t) (d t)) := by
  unfold tri
  apply pencil_arc <;> constructor <;> simp only [triA,triB]
  all_goals
    repeat' first | assumption | apply ScalarCurve.const | apply ScalarCurve.add |
      apply ScalarCurve.mul | apply curve_sub

theorem tri_frame {L : Blocks ℂ} {J : Vec 4 → Vec 4}
    (hj : Template L J) (E : Mat) (he : E.det ≠ 0)
    (hs : ∀ x, E *ᵥ J x = triStep a b c d (E *ᵥ x)) :
    Fits (tri a b c d) L := by
  refine hj.matrix tri_regular E he fun x y ↦ ?_
  rw [hs,tri_ratio]

theorem tri_chain (a d : ℂ) : Fits (tri a a a d) [(a,3),(d,1)] :=
  (chains31 a d).fits tri_regular tri_ratio

end FiniteHilbert.Segre.Four
