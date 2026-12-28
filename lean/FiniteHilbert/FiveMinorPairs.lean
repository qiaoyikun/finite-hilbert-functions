import FiniteHilbert.MinorMatrices

/-! Two symmetric size-five pencils. Their determinant forms interchange the two roots. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

def matrix (s : Bool) (x y : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  if s then
    !![0,0,y,0,0; 0,y,x,0,0; y,x,0,0,0; 0,0,0,x,0; 0,0,0,0,x]
  else
    !![0,x,0,0,0; x,y,0,0,0; 0,0,x,0,0; 0,0,0,0,y; 0,0,0,y,x]

theorem symmetric (s : Bool) (x y : ℂ) (i j : Fin 5) :
    matrix s x y i j = matrix s x y j i := by
  cases s <;> fin_cases i <;> fin_cases j <;> rfl

def pencil (s : Bool) : LinearPencil 5 where
  matrix := matrix s
  symm := symmetric s
  linear := by
    intro x y i j
    cases s <;> fin_cases i <;> fin_cases j <;> simp [matrix]

def pair (s : Bool) := (pencil s).projection

theorem entry (s : Bool) (i j : Fin 5) :
    pair s (basis 5 s(i,j)) = ![matrix s 1 0 i j,matrix s 0 1 i j] :=
  (pencil s).entry i j

theorem onto (s : Bool) : Function.Surjective (pair s) := by
  cases s
  · exact (pencil false).onto 0 1 1 1 (by intros; rfl) (by intros; rfl)
  · exact (pencil true).onto 1 2 0 2 (by intros; rfl) (by intros; rfl)

def block {k : ℕ} (s : Bool) (I J : Fin k → Fin 5) := (pencil s).block I J

theorem block_eval {k : ℕ} (s : Bool) (I J : Fin k → Fin 5) (x y : ℂ) :
    block s I J (point x y) = ((matrix s x y).submatrix I J).det :=
  (pencil s).block_eval I J x y

theorem block_mem {k : ℕ} (s : Bool) (I J : Fin k → Fin 5) :
    block s I J ∈ system (pair s) k := (pencil s).block_mem I J

end FiniteHilbert.Segre.Five.MinorExample
