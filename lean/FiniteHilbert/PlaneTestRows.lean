import FiniteHilbert.PlaneOptimal

/-! Exact sizes, targets, dimensions and both integral models for a plane cubic test. -/
open HilbertModality FiniteHilbert.Calculator
namespace FiniteHilbert.TernaryCubic.Input

def panel (named : Bool) (n : ℕ) : List Label :=
  if named then sample n else labelsFor n

def panelSize (named : Bool) (n : ℕ) : ℕ :=
  if named then n + 8 else sizeFor n

variable {n : ℕ} {marks : Bool} {l : Label} {H : HF}

theorem panel_size (marks : Bool) (n : ℕ) :
    (panel marks n).Nodup ∧ (panel marks n).length = panelSize marks n := by
  cases marks
  · exact lengths n
  exact ⟨sample_nodup n,by simp [panel,panelSize,sample,base]⟩

theorem panel_closed (P : Panel H) (marks : Bool) (n : ℕ) :
    IsLowerSet (realize P (panel marks n)) := by
  cases marks
  · exact (optimal P n).2.1
  exact sample_closed P n

theorem panel_targets (hl : l ∈ panel marks n) :
    ∀ b ∈ l.targets, b ∈ panel marks n := by
  intro b hb
  have h := (l.targets_correct relationsPanel _).mpr ⟨b,hb,rfl⟩
  obtain ⟨c,hc,he⟩ := panel_closed relationsPanel marks n h.1.le ⟨l,hl,rfl⟩
  exact (Label.injective (relationsPanel.labels.injective he)).symm ▸ hc

theorem panel_row (P : Panel H) (hl : l ∈ panel marks n) :
    (relations l.model).Represents (diagram l.vertex) ∧
    (outputs l.model).Represents (dualDiagram l.vertex) ∧
    l.dims H = dimensionsOf (P.labels l.vertex) ∧
    l.targets.Nodup ∧ (∀ b ∈ l.targets, b ∈ panel marks n) ∧
    (∀ a, Arrow (P.labels l.vertex) a ↔ ∃ b ∈ l.targets, a = P.labels b.vertex) :=
  ⟨l.models.1,l.models.2,l.dims_correct P,l.distinct_targets,panel_targets hl,
    l.targets_correct P⟩

end FiniteHilbert.TernaryCubic.Input
