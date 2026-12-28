import FiniteHilbert.PencilEvaluation
import FiniteHilbert.PencilGram

/-! An executable matrix for the determinant, using ordinary symmetric entries. -/
open HilbertModality Module LinearMap FiniteHilbert.SymSq
open FiniteHilbert.Congruence FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.Four

def Gram.matrix {R : Type} (A : Gram R) : Matrix (Fin 4) (Fin 4) R :=
  !![A.a00,A.a01,A.a02,A.a03; A.a01,A.a11,A.a12,A.a13;
     A.a02,A.a12,A.a22,A.a23; A.a03,A.a13,A.a23,A.a33]

theorem Gram.matrix_apply (A : Gram ℂ) (i j : Fin 4) :
    A.matrix i j = A.form (basisVector i) (basisVector j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Gram.matrix,Gram.form,basisVector,Pi.single_apply]

theorem read_entry {n : ℕ} (A : Projection n 2) (l : Dual ℂ (Vec 2)) (i j : Fin n) :
    toMatrix' (readMember n l (law A)) i j =
      l (tensor A (basisVector i) (basisVector j)) := by
  rw [toMatrix'_apply]
  have hv : (fun k : Fin n ↦ if k = j then (1 : ℂ) else 0) = basisVector j := by
    funext k
    simp [basisVector,Pi.single_apply]
  rw [hv,read_member]
  let v := (SymSq.dual n).symm (member (tensor A) l (basisVector j))
  exact (dual_basis i v).symm.trans <| (dual_symm _ _).trans <| by
    unfold v
    rw [LinearEquiv.apply_symm_apply]
    change l (tensor A (basisVector j) (basisVector i)) = _
    rw [tensor_symm]

theorem det_matrix (A B : Gram ℂ) (r s : ℂ) :
    detAt 4 (law (pencil A B)) r s = (r • A.matrix + s • B.matrix).det := by
  apply congrArg Matrix.det
  ext i j
  rw [read_entry,tensor_pencil,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Gram.matrix_apply,Gram.matrix_apply]
  rfl

end FiniteHilbert.Segre.Four
