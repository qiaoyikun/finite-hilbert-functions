import FiniteHilbert.JointRankIsomorphism
import FiniteHilbert.JointRankPrefix

/-! The four-vertex diagram at residual size two, with labels for each algebra class. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open RankLabel
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

def rankFour : SmallOrder 4 where
  name := !["simple","raised","double","scalar"]
  below := ![[2,3],[2,3],[3],[]]
  children := ![[2],[2],[3],[]]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def fourLabel : Fin 4 → RankLabel (Fin 2) :=
  ![.regular 1,.raised,.regular 0,.scalar]

theorem four_label_onto : Function.Surjective fourLabel := by
  rintro (i|_|_)
  · fin_cases i
    · exact ⟨2,rfl⟩
    exact ⟨0,rfl⟩
  · exact ⟨3,rfl⟩
  exact ⟨1,rfl⟩

theorem four_label_le (i j : Fin 4) :
    rankFour.enum i ≤ rankFour.enum j ↔ Rel (1 : Fin 2) (fourLabel i) (fourLabel j) := by
  change i = j ∨ i ∈ rankFour.below j ↔ _
  revert i j
  decide

theorem Fits.four_diagram (h : Fits n b m) (hm : b < m) (he : 3*b-2*m = 2) :
    ∃ E : rankFour.Vertex ≃o rankStratum n b m,
      ∀ i, Marks (rankPrefix n b m) 1 0 regularBinary (fourLabel i) (E (rankFour.enum i)).val := by
  obtain ⟨hs,hp⟩ := h.pair_lists hm he (r := 0) rfl (by decide)
  have ht : IsTop (1 : Fin 2) := fun i ↦ by omega
  exact diagram regularBinary ht hs ⟨1,by simp,by decide⟩ rfl (by decide)
    hp fourLabel four_label_onto four_label_le

end FiniteHilbert.Segre.Kronecker
