import FiniteHilbert.ExactRankLabelTest
import FiniteHilbert.SevenRankDiagram

/-! Identify the six exact rank three vertices and their order. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open RankLabel
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

def rankSix : SmallOrder 6 where
  name := !["O1","raised","O2","O3","O4","O5"]
  below := ![[2,3,4,5],[2,3,4,5],[3,4,5],[5],[5],[]]
  children := ![[2],[2],[3,4],[5],[5],[]]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def sixLabel (i : Fin 6) := sevenLabel i.castSucc

theorem six_label_le (i j : Fin 6) :
    rankSix.enum i ≤ rankSix.enum j ↔ Rel (regularFive.enum 0) (sixLabel i) (sixLabel j) := by
  rw [sixLabel,sixLabel,← seven_label_le]
  change i = j ∨ i ∈ rankSix.below j ↔
    i.castSucc = j.castSucc ∨ i.castSucc ∈ rankSeven.below j.castSucc
  revert i j
  decide

theorem exact_three_diagram (hn : 3 < n) :
    ∃ E : rankSix.Vertex ≃o exactRank n 3,
      ∀ i, Marks (exactPrefix n 3) 0 1 regularTernary (sixLabel i) (E (rankSix.enum i)).val := by
  refine exact_diagram regularTernary regular_five_top hn rfl (by decide)
    sixLabel (by decide) ?_ six_label_le
  rintro (⟨i⟩|_|_) h
  · fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    exact ⟨5,rfl⟩
  · exact (h rfl).elim
  exact ⟨1,rfl⟩

end FiniteHilbert.Segre.Kronecker
