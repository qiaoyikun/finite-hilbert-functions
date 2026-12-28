import FiniteHilbert.SharpPencil
import FiniteHilbert.NetBoundary
import FiniteHilbert.QuadraticCases
import FiniteHilbert.HigherFormula

/-!
# Terminal modality from linear operators

The positive-modality estimates include the ternary net, both
four-letter pencils, and the plane cubic. The finite side uses
the separate finite-order argument.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem quadratic_saving (hd : lastDegree H = 2) (hp : embDim H ^ 2 ≤ r * lastSize H) :
    Saving H r 1 := by
  have hs := h.slots
  rw [hd] at hs
  rcases Quadrics.at_square h.letters_pos hs hp with ⟨hn,hr,hq⟩|⟨hm,hn⟩|⟨hm,hn⟩
  · intro k x hx
    have := h.net_test hd hn hr hq k x hx
    omega
  · exact h.reflected_pencil hd hm (by omega)
  intro k x hx
  have := h.triple_test hd hn hm k x hx
  omega

theorem direct_saving (hp : embDim H ^ 2 ≤ r * lastSize H) : Saving H r 1 := by
  rcases h.degree.eq_or_lt with hd|hd
  · exact h.quadratic_saving hd.symm hp
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  intro k x hx
  have := h.test_saving ht hj k x hx
  omega

theorem direct_formula :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases lt_or_ge (r * lastSize H) (embDim H ^ 2) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp]
    exact h.zero_iff.mpr hp
  exact h.saving_exact (h.direct_saving hp) le_rfl

theorem direct_boundary (hp : embDim H ^ 2 ≤ r * lastSize H)
    (he : ¬ (lastDegree H = 2 ∧ embDim H = 4 ∧ min r (lastSize H) = 2)) :
    Saving H r 0 := by
  rcases h.degree.eq_or_lt with hd|hd
  · have hs := h.slots
    rw [← hd] at hs
    rcases Quadrics.at_square h.letters_pos hs hp with ⟨hn,hr,hq⟩|⟨hm,hn⟩|⟨hm,hn⟩
    · exact h.net_test hd.symm hn hr hq
    · exact h.pencil_strict hd.symm hm (by omega)
    exact h.triple_test hd.symm hn hm
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_saving ht hj

end FiniteHilbert.Terminal.Shape
