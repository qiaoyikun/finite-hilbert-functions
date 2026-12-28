import FiniteHilbert.QuaternaryMatrices

/-! Both radical tables are total functions of a rational label. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

namespace Label

variable (l : Label)

def outputTable := l.matrices.columns.outputTable

theorem output_correct : l.outputTable.Represents (diagram l.vertex) :=
  l.matrices.writes.output_correct l.represents

theorem has_table : l.matrices.columns.relationTable?.isSome :=
  (l.matrices.columns.table_test).mpr l.onto

def relationTable := l.matrices.columns.relationTable?.get l.has_table

theorem relation_correct : l.relationTable.Represents (dualDiagram l.vertex) := by
  obtain ⟨T,he,hT⟩ := l.matrices.writes.relation_correct l.represents (dual_pair l.vertex)
  have ht : some l.relationTable = some T :=
    (Option.some_get l.has_table).trans he
  exact (Option.some.inj ht).symm ▸ hT

theorem sizes : l.outputTable.rank = 6 ∧ l.relationTable.rank = 12 :=
  ⟨l.output_correct.rank_eq,l.relation_correct.rank_eq⟩

theorem integral :
    Descent.HasForm ℤ (diagram l.vertex) ∧ Descent.HasForm ℤ (dualDiagram l.vertex) :=
  ⟨Descent.hasForm_of_sparse l.output_correct.sparse,
    Descent.hasForm_of_sparse l.relation_correct.sparse⟩

end Label

end FiniteHilbert.Segre.Four
