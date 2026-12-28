import FiniteHilbert.MinorPolynomial

/-! A common interface for explicit symmetric pencils with homogeneous linear entries. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

structure LinearPencil (n : ℕ) where
  matrix : ℂ → ℂ → Matrix (Fin n) (Fin n) ℂ
  symm : ∀ x y i j, matrix x y i j = matrix x y j i
  linear : ∀ x y i j, x * matrix 1 0 i j + y * matrix 0 1 i j = matrix x y i j

namespace LinearPencil

variable {n k : ℕ} (P : LinearPencil n)

def data : Sym2 (Fin n) → Vec 2 :=
  Sym2.lift ⟨fun i j ↦ ![P.matrix 1 0 i j,P.matrix 0 1 i j],by
    intro i j; dsimp only; rw [P.symm 1 0 i j,P.symm 0 1 i j]⟩

def projection : Projection n 2 := (basis n).constr ℂ P.data

theorem entry (i j : Fin n) :
    P.projection (basis n s(i,j)) = ![P.matrix 1 0 i j,P.matrix 0 1 i j] := by
  rw [projection,Basis.constr_basis]
  rfl

theorem onto (i j a b : Fin n) (hx : ∀ x y, P.matrix x y i j = x)
    (hy : ∀ x y, P.matrix x y a b = y) : Function.Surjective P.projection := by
  intro v
  refine ⟨v 0 • basis n s(i,j) + v 1 • basis n s(a,b),?_⟩
  rw [map_add,map_smul,map_smul,entry,entry,hx,hx,hy,hy]
  funext t; fin_cases t <;> simp

theorem eval_entry (i j : Fin n) (x y : ℂ) :
    point x y (tensor P.projection (basisVector i) (basisVector j)) = P.matrix x y i j := by
  rw [tensor_apply,mul_basis,entry,point_apply]
  exact P.linear _ _ _ _

def block (I J : Fin k → Fin n) :=
  Minors.minor P.projection (basisVector ∘ I) (basisVector ∘ J)

theorem block_eval (I J : Fin k → Fin n) (x y : ℂ) :
    P.block I J (point x y) = ((P.matrix x y).submatrix I J).det := by
  unfold block Minors.minor
  congr 1
  ext i j
  exact eval_entry _ _ _ _ _

theorem block_mem (I J : Fin k → Fin n) :
    P.block I J ∈ system P.projection k := Minors.mem _ _ _

end LinearPencil

end FiniteHilbert.SymSq.Minors
