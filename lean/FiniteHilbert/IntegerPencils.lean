import FiniteHilbert.GramEvaluation
import FiniteHilbert.PencilPivotCriterion

/-! An integer pair of symmetric four by four matrices, in product coordinates. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

structure MatrixPair where
  A : Gram ℤ
  B : Gram ℤ
  deriving Repr

def Gram.coeff (S : Gram ℤ) : Sym2 (Fin 4) → ℤ :=
  Sym2.lift ⟨fun i j ↦ S.matrix i j,by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩

def MatrixPair.columns (M : MatrixPair) : Columns 4 :=
  fun p ↦ ![M.A.coeff p,M.B.coeff p]

noncomputable def MatrixPair.realize (M : MatrixPair) : Projection 4 2 :=
  pencil (M.A.map Int.cast) (M.B.map Int.cast)

theorem Gram.cast_matrix (S : Gram ℤ) (i j : Fin 4) :
    (S.matrix i j : ℂ) = (S.map Int.cast).matrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem MatrixPair.entries (M : MatrixPair) (i j : Fin 4) :
    (fun k ↦ (M.columns s(i,j) k : ℂ)) =
      ![(M.A.matrix i j : ℂ),(M.B.matrix i j : ℂ)] := by
  funext k
  fin_cases k <;> rfl

theorem MatrixPair.writes (M : MatrixPair) :
    M.columns.Writes M.realize 1 := by
  refine ⟨one_ne_zero,fun p ↦ ?_⟩
  refine Sym2.inductionOn p fun i j k ↦ ?_
  rw [one_mul,← mul_basis]
  change _ = tensor (pencil (M.A.map Int.cast) (M.B.map Int.cast))
    (basisVector i) (basisVector j) k
  rw [tensor_pencil,← Gram.matrix_apply,← Gram.matrix_apply,← Gram.cast_matrix,← Gram.cast_matrix]
  exact congrFun (M.entries i j) k

theorem MatrixPair.projection (M : MatrixPair) : M.columns.projection = M.realize := by
  apply (basis 4).ext
  intro p
  funext i
  simpa only [one_mul] using
    (M.columns.writes.at_basis p i).symm.trans (M.writes.at_basis p i)

end FiniteHilbert.Segre.Four
