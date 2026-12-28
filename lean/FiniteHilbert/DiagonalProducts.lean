import FiniteHilbert.DiagonalPencil

/-! The diagonal radical law in the companion's input and output coordinates. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Diagonal

open scoped Classical
open Four
variable {n j : ℕ} {u : Vec n} {t : ℂ} {x y : Classes [1,n,2]}
open SymSq Congruence RegularPencil

def generator (i : Fin n) := Quad.left n 2 (Pi.single i 1)
def basic (n : ℕ) (i : Fin 2) := Quad.right n 2 (Pi.single i 1)

theorem output_pair (n : ℕ) (t : ℂ) :
    Quad.right n 2 ![1,t] = basic n 0 + t • basic n 1 := by
  unfold basic
  rw [← map_smul,← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [Pi.single_apply]

theorem products (u : Vec n) (i j : Fin n) :
    law (pencil u) (generator i) (generator j) =
      if j = i then basic n 0 + (u i) • basic n 1 else 0 := by
  rw [law_apply,generator,generator,Quad.front_left,Quad.front_left]
  change Quad.right n 2 (tensor (pencil u) (Pi.single i 1) (Pi.single j 1)) = _
  rw [axis_product]
  split
  · exact output_pair n (u i)
  exact map_zero _

theorem annihilates (u : Vec n) (i : Fin 2) (z : Vec (n+2)) :
    law (pencil u) (basic n i) z = 0 ∧ law (pencil u) z (basic n i) = 0 := by
  simp [law_apply,basic,Quad.front_right]

end FiniteHilbert.Segre.Diagonal
