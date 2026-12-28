import FiniteHilbert.ClearColumns
import FiniteHilbert.GramIndependence
import FiniteHilbert.DeterminantInput

/-! Exact output products and polar relations from the two input matrices. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable (A B : Gram ℚ)

def rationalColumns : RationalColumns 4 :=
  Sym2.lift ⟨fun i j ↦ column A B (i,j),by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩

def denominator := (rationalColumns A B).denominator

def inputColumns := (rationalColumns A B).cleared

theorem input_writes :
    (inputColumns A B).Writes (complexify A B) (denominator A B : ℂ) := by
  apply RationalColumns.writes
  intro p
  refine Sym2.inductionOn p fun i j h ↦ ?_
  exact congrFun (column_cast overC A B i j) h

theorem input_product (i j : Fin 4) :
    (fun k ↦ ((inputColumns A B s(i,j) k : ℤ) : ℂ)) =
      (denominator A B : ℂ) • ![(A.matrix i j : ℂ),(B.matrix i j : ℂ)] := by
  funext k
  rw [(input_writes A B).at_basis]
  change _ = (denominator A B : ℂ) * _
  rw [complexify,← column_cast]
  fin_cases k <;> rfl

theorem input_pivots :
    (inputColumns A B).relationTable?.isSome ↔ Function.Surjective (complexify A B) := by
  rw [Columns.relationTable?,Option.isSome_map]
  exact (input_writes A B).pivots_iff

end FiniteHilbert.Segre.Four.Probe
