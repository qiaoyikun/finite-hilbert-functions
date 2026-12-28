import FiniteHilbert.PencilOptimal
import FiniteHilbert.CubicPencilReport

/-! Exact sizes, targets, dimensions and integral models for a cubic pencil test. -/
open HilbertModality FiniteHilbert.Calculator
namespace FiniteHilbert.BinaryPencil.Sample

def panel (named : Bool) (n : ℕ) : List Label :=
  if named then sample n else labelsFor n

def panelSize (named : Bool) (n : ℕ) : ℕ :=
  if named then n + 6 else sizeFor n

variable {n : ℕ} {marks : Bool} {l : Label}

theorem panel_size (marks : Bool) (n : ℕ) :
    (panel marks n).Nodup ∧ (panel marks n).length = panelSize marks n := by
  cases marks
  · exact lengths n
  exact ⟨nodup n,by simp [panel,panelSize,sample,base]⟩

theorem panel_closed (marks : Bool) (n : ℕ) :
    IsLowerSet (points (panel marks n)) := by
  cases marks
  · exact (optimal n).2.1
  exact sample_closed n

theorem panel_targets (hl : l ∈ panel marks n) :
    ∀ b ∈ l.targets, b ∈ panel marks n := by
  intro b hb
  have h := (l.targets_correct _).mpr ⟨b,hb,rfl⟩
  obtain ⟨c,hc,he⟩ := panel_closed marks n h.1.le ⟨l,hl,rfl⟩
  exact (Label.injective (diagram.injective he)).symm ▸ hc

theorem panel_row (hl : l ∈ panel marks n) :
    l.table.sparse.Represents (diagram l.vertex) ∧
    l.dimensions = dimensionsOf (diagram l.vertex) ∧
    l.targets.Nodup ∧ (∀ b ∈ l.targets, b ∈ panel marks n) ∧
    (∀ a, Arrow (diagram l.vertex) a ↔ ∃ b ∈ l.targets, a = diagram b.vertex) :=
  ⟨l.correct.sparse,l.dimensions_correct,l.nodup,panel_targets hl,l.targets_correct⟩

end FiniteHilbert.BinaryPencil.Sample
