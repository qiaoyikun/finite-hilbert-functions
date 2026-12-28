import FiniteHilbert.PencilLevels
import FiniteHilbert.TwoMoves

/-! Every maximal vertex admits the same atomic extensions by a second vertex. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.BinaryPencil

open Vertex
variable {S : Set (Classes H)} {n : ℕ} {x : Classes H}

variable {v w : Vertex} {t s : Option ℂ}

theorem top_le_iff : regular t ≤ v ↔ v ≤ regular t ∧ level v = 2 := by
  cases v <;> simp [below_iff,Below,level,eq_comm]

theorem high_link (hl : level v = level w) (hb : v ≤ regular t ↔ w ≤ regular s) :
    Diagrams.Link (diagram (regular t)) (diagram v) (diagram (regular s)) (diagram w) := by
  refine ⟨(orbit _).trans (orbit (regular s)).symm,by rw [orbit,orbit,hl],?_,?_,?_,?_⟩
  · rw [diagram.le_iff_le,diagram.le_iff_le,top_le_iff,top_le_iff,hb,hl]
  · rw [diagram.le_iff_le,diagram.le_iff_le,hb]
  · rw [arrow_iff,arrow_iff,edge,edge,hb,hl]
    rfl
  rw [arrow_iff,arrow_iff,edge,edge,top_le_iff,top_le_iff,hb,hl]
  rfl

theorem avoid_sign (s : Option ℂ) :
    ∃ w, level w = 1 ∧ ¬w ≤ regular s := by
  by_cases hp : s = some 1
  · refine ⟨minus,rfl,?_⟩
    simp [below_iff,Below,hp,show (1:ℂ) ≠ -1 by norm_num]
  exact ⟨plus,rfl,by simp [below_iff,Below,hp]⟩

theorem match_partner (t s : Option ℂ) (v : Vertex) :
    ∃ w, Diagrams.Link (diagram (regular t)) (diagram v) (diagram (regular s)) (diagram w) := by
  by_cases he : level v = 1
  · by_cases hb : v ≤ regular t
    · exact ⟨triple,high_link he (iff_of_true hb (by simp [below_iff,Below]))⟩
    obtain ⟨w,hw,hw'⟩ := avoid_sign s
    exact ⟨w,high_link (he.trans hw.symm) (iff_of_false hb hw')⟩
  cases v with
  | pure => exact ⟨Vertex.pure,high_link rfl (by simp [below_iff,Below])⟩
  | regular a =>
    by_cases ha : a = t
    · exact ⟨regular s,high_link rfl (by simp [ha])⟩
    obtain ⟨b,hb⟩ := exists_ne s
    exact ⟨regular b,high_link rfl (by simp [below_iff,Below,ha,hb])⟩
  | _ => exact (he rfl).elim

theorem match_high (t s : Option ℂ) (a : Classes H) :
    ∃ b, Diagrams.Link (diagram (regular t)) a (diagram (regular s)) b := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  obtain ⟨w,hw⟩ := match_partner t s v
  exact ⟨_,hw⟩

end FiniteHilbert.BinaryPencil
