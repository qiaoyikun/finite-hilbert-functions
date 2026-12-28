import FiniteHilbert.TernaryTests
import FiniteHilbert.TernaryArcs
import FiniteHilbert.SmallDiagram

/-! F12. Seven polynomial tests exclude every unlisted specialization. -/

noncomputable section
open HilbertModality HilbertModality.Ternary
namespace FiniteHilbert.Twelve

variable {s : ℕ} (B : FrameAt s)

set_option synthInstance.maxSize 512 in
private theorem compare_all :
    ∀ i j : Fin 10,
      (i ∈ [2,3,4,5,6,7,8,9] → j ∉ [0,1]) →
      (i ∈ [4,5,6,7,8,9] → j ∉ [0,1,2,3]) →
      (i ∈ [7,8,9] → j ∉ [0,1,4,5,6]) →
      (i ∈ [1,3,4,5,6,7,8,9] → j ∉ [0,2]) →
      (i ∈ [3,5,6,7,8,9] → j ∉ [4]) →
      (i ∈ [6,8,9] → j ∉ [5,7]) →
      (i ∈ [9] → j ∉ [8]) →
      j = i ∨ j ∈ Fixed.f12.below i := by decide

theorem necessary (i j : Fin 10) (h : Degenerates (table B i) (table B j)) :
    j = i ∨ j ∈ Fixed.f12.below i := by
  have he : 4 ≤ s+4 := by omega
  unfold table at h
  exact compare_all i j (discr_test.exclude he h) (minor_test.exclude he h)
    (leading_test.exclude he h) (net_test.exclude he h) (common_test.exclude he h)
    (detB_test.exclude he h) (xx_test.exclude he h)

def diagram (s : ℕ) : Fixed.f12.Vertex ≃o Classes (Ternary.F s) :=
  let B := (basis s).some
  Fixed.f12.diagram (table B) (fun _ ↦ mem B _) (cover B) (step B) (necessary B)

end FiniteHilbert.Twelve
