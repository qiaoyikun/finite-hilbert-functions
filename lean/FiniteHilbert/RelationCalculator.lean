import FiniteHilbert.RelationTables
import FiniteHilbert.QuarticCalculator

/-!
# Certified recognition and output for a quartic relation
-/

open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Calculator
open scoped ENat
namespace FiniteHilbert.TerminalQuartic.Relation

def dimensionReport (l : Label) : Dimensions := dimensionData K l.presentation

theorem report_correct (l : Label) :
    dimensionReport l = dimensionsOf (diagram l.vertex) := by
  apply dimensionData_spec
  rw [dimensions]
  cases l <;> rfl

theorem targets (l : Label) (b : Classes K) :
    Arrow (diagram l.vertex) b ↔ ∃ m ∈ l.targets, b = diagram m.vertex := by
  obtain ⟨a,rfl⟩ := pair.dualEquiv.surjective b
  refine (pair.arrow_iff _ _).trans ((l.targets_correct a).trans ?_)
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ pair.dualEquiv.injective.eq_iff.symm

theorem answer {x : Input} {l : Label} (h : x.classify = some l) :
    ∃ a : Classes K, Holds a.out.val x.cast ∧
      (tableZ l).sparse.Represents a ∧ dimensionsOf a = dimensionReport l ∧
      valencies a = (Label.size l.incoming,(l.targets.length : ℕ∞)) ∧
      (∀ b, Arrow a b ↔ ∃ m ∈ l.targets, b = diagram m.vertex) :=
  ⟨_,classify_iff.mp h,(table_correct l).sparse,(report_correct l).symm,
    (valencies_eq _).trans l.counts_correct,targets l⟩

end FiniteHilbert.TerminalQuartic.Relation
