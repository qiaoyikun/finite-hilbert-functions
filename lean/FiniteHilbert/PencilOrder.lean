import FiniteHilbert.PencilArcs
import FiniteHilbert.PencilDet
import FiniteHilbert.PencilIncidence

/-! The five closed conditions exclude precisely the missing comparisons. -/
namespace FiniteHilbert.Pencils

set_option synthInstance.maxSize 512 in
private theorem compare_all :
    ∀ i j : Fin 8,
      (i ∈ [1,2,3,4,5,6,7] → j ∉ [0]) →
      (i ∈ [3,4,5,6,7] → j ∉ [1,2]) →
      (i ∈ [5,6,7] → j ∉ [3,4]) →
      (i ∈ [2,4,6,7] → j ∉ [0,1,3,5]) →
      (i ∈ [5,7] → j ∉ [6]) →
      j = i ∨ j ∈ Fixed.pencils.below i := by decide

theorem necessary (i j : Fin 8) (h : Approaches (shape i) (shape j)) :
    j = i ∨ j ∈ Fixed.pencils.below i :=
  compare_all i j (disc_test.exclude h) (hess_test.exclude h) (singular_test.exclude h)
    (square_test.exclude h) (factor_test.exclude h)

end FiniteHilbert.Pencils
