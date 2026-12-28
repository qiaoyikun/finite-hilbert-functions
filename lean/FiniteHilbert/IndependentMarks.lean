import FiniteHilbert.IndependentCross
import FiniteHilbert.CommonCard
import FiniteHilbert.MarkSwaps
import FiniteHilbert.LevelProduct
import FiniteHilbert.PacketDegree

/-! Marked classes on independent support are in bijection with points. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Moments
variable {t m : ℕ} {L : Subfield ℂ}

theorem IndependentSupport.vector_eq (hu : IndependentSupport k u) (hs : 5 ≤ distinct u) :
    Marked.vector u i = Marked.vector u j ↔ u i = u j := by
  refine ⟨fun he ↦ ?_,Marked.same_point⟩
  obtain ⟨π,hπ,rfl⟩ := Marked.same_vector.mp he
  exact (hu.rigid hs hπ i).symm

theorem IndependentSupport.mark_count (hu : IndependentSupport k u) (hs : 5 ≤ distinct u)
    (P : ℕ → Prop) : (Marked.vectors u P).card = (Marked.marks u P).card :=
  common_card (f := Marked.vector u) (g := u) (fun _ _ ↦ hu.vector_eq hs) _


theorem IndependentSupport.packet_size (hu : IndependentSupport k u) (hs : 5 ≤ distinct u)
    (ht : Separates u t) : Moments.height (packet u t) = distinct u := by
  rw [packet_degree ht,hu.mark_count hs]
  simp [Marked.marks,distinct,support]

theorem IndependentSupport.factor_size (hu : IndependentSupport k u) (hs : 5 ≤ distinct u)
    (ht : Separates u t) (m : ℕ) :
    (levelPoly u t m).natDegree = (Marked.marks u (· = m)).card :=
  (level_degree ht m).trans (hu.mark_count hs _)

end FiniteHilbert.BinaryForms
