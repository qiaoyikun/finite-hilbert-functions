import FiniteHilbert.QuarticNamed
import FiniteHilbert.RelationCalculator

/-!
# Correctness of every row in the quartic test calculator

The ambient targets of every displayed class are all retained.
The same list of labels works on both sides of the duality.
-/
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Calculator
namespace FiniteHilbert.TerminalQuartic

variable {named : Bool} {n : ℕ} {l : Label}

theorem panel_targets (hl : l ∈ panel named n) :
    ∀ b ∈ l.targets, b ∈ panel named n := by
  have h : Shape H 4 := shape (n := 2) (d := 4) (q := 1) (r := 4)
    (by decide) (by decide) (by decide) rfl
  have hlow := (panel_optimal diagram dimensions h (by decide) named n).2.1
  intro b hb
  have ha := (l.targets_correct _).mpr ⟨b,hb,rfl⟩
  obtain ⟨c,hc,he⟩ := hlow ha.1.le ⟨l,hl,rfl⟩
  exact (Label.injective (diagram.injective he)).symm ▸ hc

theorem panel_row (hl : l ∈ panel named n) :
    l.table.sparse.Represents (diagram l.vertex) ∧
    (Relation.tableZ l).sparse.Represents (Relation.diagram l.vertex) ∧
    l.dimensions = dimensionsOf (diagram l.vertex) ∧
    Relation.dimensionReport l = dimensionsOf (Relation.diagram l.vertex) ∧
    l.targets.Nodup ∧ (∀ b ∈ l.targets, b ∈ panel named n) ∧
    (∀ a, Arrow (diagram l.vertex) a ↔ ∃ b ∈ l.targets, a = diagram b.vertex) ∧
    (∀ a, Arrow (Relation.diagram l.vertex) a ↔
      ∃ b ∈ l.targets, a = Relation.diagram b.vertex) :=
  ⟨l.correct.sparse,(Relation.table_correct l).sparse,l.dimensions_correct,
    Relation.report_correct l,l.nodup,panel_targets hl,l.targets_correct,Relation.targets l⟩

end FiniteHilbert.TerminalQuartic
