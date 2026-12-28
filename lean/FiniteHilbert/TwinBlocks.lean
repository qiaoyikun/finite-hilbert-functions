import FiniteHilbert.PencilTwin
import FiniteHilbert.PencilFrames

/-! The two lists concatenate, with their eigenvalue labels unaltered. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {a b c d e f : ℂ} {L M : Blocks ℂ}

theorem twin_fits (h : Records (piece a b c) L) (k : Records (piece d e f) M) :
    Fits (twin a b c d e f) (L ++ M) := by
  let u : (Vec 2 × Vec 2) ≃ₗ[ℂ] Vec 4 :=
    { toFun x := ![x.1 0,x.1 1,x.2 0,x.2 1]
      invFun x := (![x 0,x 1],![x 2,x 3])
      left_inv x := by
        apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
      right_inv x := by funext i; fin_cases i <;> rfl
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }
  have hr : Regular (tensor (twin a b c d e f)) first := twin_regular
  refine ⟨hr,(h.prod k).transfer ⟨u,fun x ↦ hr.ext fun y ↦ ?_⟩⟩
  rw [op,ratio_spec,tensor_twin,tensor_twin]
  change hyper ![a*x.1 0+c*x.1 1,b*x.1 0+a*x.1 1,d*x.2 0+f*x.2 1,e*x.2 0+d*x.2 1] y =
    lower a b c d e f ![x.1 0,x.1 1,x.2 0,x.2 1] y
  simp [hyper,lower]
  ring

end FiniteHilbert.Segre.Four
