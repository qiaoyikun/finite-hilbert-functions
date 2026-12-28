import FiniteHilbert.NamedRankQuery
import FiniteHilbert.PencilRankRequest

/-! The strings sent to the printer recover every key and every list of immediate targets. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator Collision

abbrev RankRows := List (String × List String)

def rankName (k : Key) : String :=
  match k.2 with
  | .inr label => label
  | .inl i => s!"#{i}"

def rankRows (g : Table) : RankRows :=
  g.map fun row ↦ (rankName row.1,row.2.map rankName)

def readRankRows (rows : RankRows) : Table :=
  let key : String → Key := fun s ↦ (0,.inr s)
  rows.map fun row ↦ (key row.1,row.2.map key)

theorem rankTable_readback (w : ℕ) : readRankRows (rankRows (rankTable w)) = rankTable w := by
  unfold rankTable
  split <;> rfl

theorem RankReport.graph_readback {q : RankReport} {g : Table} (hg : q.graph = some g) :
    readRankRows (rankRows g) = g := by
  cases q with
  | empty => cases hg; rfl
  | finite w => cases hg; exact rankTable_readback w
  | continuum _ => cases hg

def RankRequest.diagram (a : RankRequest) : Option (ℕ × RankRows) :=
  match a.residual with
  | some _ => none
  | none => (rankQuery a.n a.b a.active).graph.map fun g ↦ ((sizes g).2,rankRows g)

theorem RankRequest.diagram_spec (a : RankRequest) (ha : a.residual = none) :
    (a.diagram.isSome ↔ a.family.Finite) ∧
    ∀ c rows, a.diagram = some (c,rows) →
      c = inside a.family ∧ TableCorrect a.family (readRankRows rows) ∧
      NamedCorrect a.family (readRankRows rows) (rankMeaning a.n a.b a.active) := by
  rcases a with ⟨n,b,_|r,m⟩
  · constructor
    · simp only [diagram,family,Option.isSome_map]
      exact rankQuery_graph_iff n b m
    intro c rows h
    simp only [diagram] at h
    obtain ⟨g,hg,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [RankReport.graph_readback hg]
    have ht := rankQuery_certificate hg
    exact ⟨congrArg Prod.snd ht.1.2.2.1,ht⟩
  cases ha

theorem readRank_diagram {xs : List ℕ} {a : RankRequest}
    (h : readRank false xs = some a) :
    (a.diagram.isSome ↔ a.family.Finite) ∧
    ∀ c rows, a.diagram = some (c,rows) →
      c = inside a.family ∧ TableCorrect a.family (readRankRows rows) ∧
      NamedCorrect a.family (readRankRows rows) (rankMeaning a.n a.b a.active) := by
  apply a.diagram_spec
  have he := ((readRank_iff _ _ _).mp h).1
  cases hr : a.residual with
  | none => rfl
  | some r => rw [hr] at he; contradiction

end FiniteHilbert.Segre.Kronecker
