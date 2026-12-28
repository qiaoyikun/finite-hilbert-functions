import FiniteHilbert.PencilRelations

/-! The diagram of two quadratic relations is dual to the output diagram. -/

noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

def relationDiagram : Fixed.pencils.Vertex ≃o Classes [1,3,4] :=
  outputDiagram.trans (dualOrderIso (by decide) (by decide) (by decide) (by decide))

theorem dual_pair (i : Fixed.pencils.Vertex) :
    DualPair (outputDiagram i) (relationDiagram i) :=
  dual_spec (by decide) (by decide) (by decide) _

end FiniteHilbert.Pencils
