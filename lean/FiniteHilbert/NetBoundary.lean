import FiniteHilbert.TwoCenters
import FiniteHilbert.NetCount
import FiniteHilbert.PairEvaluation
import FiniteHilbert.BoundarySaving
import FiniteHilbert.ClassLayers

/-!
# Ternary nets from the first two image dimensions

The same estimate rules out a one-parameter family on smaller orbits.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem net_test (hd : lastDegree H = 2) (hn : embDim H = 3)
    (hr : r = 3) (hq : lastSize H = 3) : Saving H r 0 := by
  intro k x hx
  obtain ⟨T,t,s,c,ht,hv,hl,hc⟩ := class_leading h k hx
  have he := Quadrics.adjacent_cost hd h.degree h.letters_pos ⊥ T t s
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

theorem net_formula (hd : lastDegree H = 2) (hn : embDim H = 3)
    (hr : r = 3) (hq : lastSize H = 3) : ModalityExactly H 1 := by
  have he := h.saving_exact (h.net_test hd hn hr hq) (by decide)
  rwa [hr,hq,hn] at he

end FiniteHilbert.Terminal.Shape
