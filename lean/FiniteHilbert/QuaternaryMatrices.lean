import FiniteHilbert.RegularMatrices
import FiniteHilbert.TernaryMatrices
import FiniteHilbert.MovingMatrices

/-! One executable integer pair for every rational quaternary label. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

open SingularPencil.FourVariables

def singularMatrices : Fin 9 → MatrixPair := Fin.cons essentialZ ternaryZ

theorem singular_integral (i : Fin 9) :
    law (singularMatrices i).realize ∈ orbit (singularPoint i) := by
  change _ ∈ orbit (label i)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact essential_integral
  rw [singularMatrices,Fin.cons_succ,label,Fin.cons_succ]
  exact ternary_integral _

def fixedMatrices (i : Fin 21) :=
  Sum.elim regularMatrices singularMatrices ((finSumFinEquiv (m := 12) (n := 9)).symm i)

theorem fixed_integral (i : Fin 21) :
    law (fixedMatrices i).realize ∈ orbit (fixed i) := by
  unfold fixedMatrices fixed
  cases (finSumFinEquiv (m := 12) (n := 9)).symm i with
  | inl j => exact regular_integral j
  | inr j => exact singular_integral j

def Label.matrices : Label → MatrixPair
  | .core i => fixedMatrices i
  | .moving t => movingMatrices t

theorem Label.represents (l : Label) :
    law l.matrices.realize ∈ orbit (diagram l.vertex) := by
  cases l with
  | core i => exact fixed_integral i
  | moving t => exact moving_integral t

theorem Label.onto (l : Label) : Function.Surjective l.matrices.columns.projection := by
  rw [MatrixPair.projection]
  exact surj_of_orbit l.represents

end FiniteHilbert.Segre.Four
