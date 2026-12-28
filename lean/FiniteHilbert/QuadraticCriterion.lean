import FiniteHilbert.BoundarySaving
import FiniteHilbert.ClassLayers
import FiniteHilbert.QuadraticSaving
import FiniteHilbert.TwoWeights

/-!
# From the bounds on quadrics to the class parameter criterion
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem triple_test (hd : lastDegree H = 2) (hn : 4 ≤ embDim H)
    (hm : 3 ≤ min r (lastSize H)) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,c,ht,hl,hc⟩ := class_layers h k hx
  have hu := Quadrics.codim hd h.degree T ht t
  have hb := Quadrics.cost hd h.degree ⊥ T t
  rw [← h.slots,add_comm (lastSize H) r] at hu hb
  have hz : 0 < Quadrics.shiftRank T t := Quadrics.rank_pos ht (t/2)
  apply hc.trans
  exact Quadrics.triple_saving hl (by omega) (by omega) hn
    (by rw [add_comm,h.slots,hd]) hu hz (by omega)

theorem pencil_test {b : ℕ} (hd : lastDegree H = 2) (hm : min r (lastSize H) = 2)
    (he : ∀ (T : Square (embDim H)), ¬ Scalar T → ∀ t s : ℂ,
      trSize ⊥ (Flow.entries T) + finrank ℂ ((induced h.degree T).eigenspace t) +
        remainder (induced h.degree T) t s + 2 ≤
        2*monomialCount (embDim H) (lastDegree H)+b) :
    Saving H r b := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have hb := Quadrics.cost hd h.degree ⊥ T t
  have hh := he T ht t s
  rw [← h.slots,add_comm (lastSize H) r] at hb hh
  have hz : 0 < Quadrics.shiftRank T t := Quadrics.rank_pos ht (t/2)
  exact hc.trans (Quadrics.pencil_saving hl hm hv hz (by omega) hh)

theorem pencil_bound {b : ℕ} (hd : lastDegree H = 2)
    (hm : min r (lastSize H) = 2) (hn : 9 ≤ embDim H + 4*b) :
    Saving H r b := by
  apply h.pencil_test hd hm
  intro T _ t s
  have := Quadrics.two_cost hd h.degree ⊥ T t s
  omega

end FiniteHilbert.Terminal.Shape
