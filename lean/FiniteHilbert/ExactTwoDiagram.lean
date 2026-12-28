import FiniteHilbert.ExactRankLabelTest
import FiniteHilbert.FourRankDiagram

/-! Identify the rank two labels in the three-vertex diagram. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open RankLabel
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

def rankThree : SmallOrder 3 := { three with name := !["simple","raised","double"] }

def threeLabel (i : Fin 3) := fourLabel i.castSucc

theorem three_label_le (i j : Fin 3) :
    rankThree.enum i ≤ rankThree.enum j ↔ Rel (1 : Fin 2) (threeLabel i) (threeLabel j) := by
  rw [threeLabel,threeLabel,← four_label_le]
  change i = j ∨ i ∈ rankThree.below j ↔
    i.castSucc = j.castSucc ∨ i.castSucc ∈ rankFour.below j.castSucc
  revert i j
  decide

theorem exact_two_diagram (hn : 2 < n) :
    ∃ E : rankThree.Vertex ≃o exactRank n 2,
      ∀ i, Marks (exactPrefix n 2) 0 0 regularBinary (threeLabel i) (E (rankThree.enum i)).val := by
  refine exact_diagram regularBinary (t := 1) (fun i ↦ by omega) hn rfl (by decide)
    threeLabel (by decide) ?_ three_label_le
  rintro (i|_|_) h
  · fin_cases i
    · exact ⟨2,rfl⟩
    exact ⟨0,rfl⟩
  · exact (h rfl).elim
  exact ⟨1,rfl⟩

end FiniteHilbert.Segre.Kronecker
