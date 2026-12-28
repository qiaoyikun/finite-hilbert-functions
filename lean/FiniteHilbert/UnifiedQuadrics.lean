import FiniteHilbert.QuadraticPairCost
import FiniteHilbert.LeadingPlane
import FiniteHilbert.NetCount
import FiniteHilbert.PairEvaluation
import FiniteHilbert.BoundarySaving
import FiniteHilbert.ClassLayers

/-!
# Uniform quadratic estimate for relation planes of any dimension

For four or more generators the first two drops suffice as soon as
both sides have dimension at least two. The ternary net uses the
same joint estimate together with the cyclic bound.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem plane_saving (hd : lastDegree H = 2) (hn : 4 ≤ embDim H)
    (hr : 2 ≤ r) (hq : 2 ≤ lastSize H) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have he := Quadrics.quadratic_drops hd h.degree ⊥ T ht hn t s
  have hp := hl.plane hv hr hq
  rw [← h.slots,add_comm (lastSize H) r] at he
  dsimp only at he
  omega

theorem ternary_saving (hd : lastDegree H = 2) (hn : embDim H = 3)
    (hr : r = 3) (hq : lastSize H = 3) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have he := Quadrics.two_drops hd h.degree ⊥ T t s
  have he' : trSize ⊥ (Flow.entries T) + finrank ℂ ((induced h.degree T).eigenspace t) +
      remainder (induced h.degree T) t s ≤ (embDim H)^2 + 2 := by split_ifs at he <;> omega
  have hu := Quadrics.codim hd h.degree T ht t
  have hs : monomialCount (embDim H) (lastDegree H) = 6 := by rw [hn,hd]; rfl
  have hp := hl.net hr hq (by omega) hv
  have hne : embDim H ^ 2 = 9 := by rw [hn]; decide
  rw [hr,hq]
  by_cases hh : trSize ⊥ (Flow.entries T) ≤ 6
  · omega
  have ha (a : ℂ) : finrank ℂ ((letters T).eigenspace a) ≤ 1 := by
    have := eigenspace_cost ⊥ T a
    by_contra! hg
    have := Nat.pow_le_pow_left (show 2 ≤ finrank ℂ ((letters T).eigenspace a) from hg) 2
    omega
  have := Quadrics.cyclic_pair hd h.degree T ha t s
  omega

end FiniteHilbert.Terminal.Shape
