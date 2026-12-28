import FiniteHilbert.JointRankIsomorphism
import FiniteHilbert.JointRankPrefix

/-! The seven-vertex order for joint ranks with residual size three. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open RankLabel
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

def rankSeven : SmallOrder 7 where
  name := !["O1","raised","O2","O3","O4","O5","scalar"]
  below := ![[2,3,4,5,6],[2,3,4,5,6],[3,4,5,6],[5,6],[5,6],[6],[]]
  children := ![[2],[2],[3,4],[5],[5],[6],[]]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def sevenLabel : Fin 7 → RankLabel regularFive.Vertex :=
  ![.regular (regularFive.enum 0),.raised,.regular (regularFive.enum 1),
    .regular (regularFive.enum 2),.regular (regularFive.enum 3),
    .regular (regularFive.enum 4),.scalar]

theorem seven_label_onto : Function.Surjective sevenLabel := by
  rintro (⟨i⟩|_|_)
  · fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  exact ⟨1,rfl⟩

theorem seven_label_le (i j : Fin 7) :
    rankSeven.enum i ≤ rankSeven.enum j ↔
    Rel (regularFive.enum 0) (sevenLabel i) (sevenLabel j) := by
  letI : DecidableLE regularFive.Vertex := fun x y ↦
    inferInstanceAs (Decidable (x.idx = y.idx ∨ x.idx ∈ regularFive.below y.idx))
  change i = j ∨ i ∈ rankSeven.below j ↔ _
  revert i j
  decide

theorem regular_five_top : IsTop (regularFive.enum 0) := by
  rintro ⟨i⟩
  change i = 0 ∨ i ∈ regularFive.below 0
  revert i
  decide

theorem Fits.seven_diagram (h : Fits n b m) (hm : b < m) (he : 3*b-2*m = 3) :
    ∃ E : rankSeven.Vertex ≃o rankStratum n b m,
      ∀ i, Marks (rankPrefix n b m) 1 1 regularTernary (sevenLabel i)
        (E (rankSeven.enum i)).val := by
  obtain ⟨hs,hp⟩ := h.pair_lists hm he (r := 1) rfl (by decide)
  exact diagram regularTernary regular_five_top hs ⟨1,by simp,by decide⟩ rfl (by decide)
    hp sevenLabel seven_label_onto seven_label_le

end FiniteHilbert.Segre.Kronecker
