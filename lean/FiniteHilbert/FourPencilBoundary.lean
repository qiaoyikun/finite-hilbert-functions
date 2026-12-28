import FiniteHilbert.FourCyclic
import FiniteHilbert.LargeGap
import FiniteHilbert.QuadraticCriterion

/-!
# The strict parameter drop for pencils in four letters
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem four_test (hd : lastDegree H = 2) (hn : embDim H = 4)
    (hm : min r (lastSize H) = 2) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have hb : trSize ⊥ (Flow.entries T) + finrank ℂ ((induced h.degree T).eigenspace t) +
      remainder (induced h.degree T) t s ≤ 18 := by
    by_cases hh : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1
    · exact Quadrics.thin_pair hd h.degree ⊥ hn T hh t s hv
    push_neg at hh
    obtain ⟨a,ha⟩ := hh
    have he : 2 ≤ Quadrics.mult T (2*a) := by
      rw [Module.End.eigenspace_def] at ha
      rw [Quadrics.mult,show 2*a/2=a by ring]
      exact ha
    exact Quadrics.large_pair hd h.degree ⊥ T ht hn ⟨_,he⟩ t s hv
  have he := Quadrics.cost hd h.degree ⊥ T t
  have hs : r + lastSize H = 10 := by rw [add_comm,h.slots,hd,hn]; rfl
  rw [← h.slots,add_comm (lastSize H) r] at he
  have hz : 0 < Quadrics.shiftRank T t := Quadrics.rank_pos ht (t/2)
  exact hc.trans (Quadrics.pencil_saving hl hm hv hz (by omega) (by omega))

end FiniteHilbert.Terminal.Shape
