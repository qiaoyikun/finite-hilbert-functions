import FiniteHilbert.TerminalLoss
import FiniteHilbert.TerminalHighDegree

/-!
# Exact modality for every terminal function of degree at least four

Use restriction if the smaller dimension m is below N_{d-1}.
Otherwise the one-step invariant-plane estimate saves at least m.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem degree_four_up (hd : 4 ≤ lastDegree H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases lt_or_ge (min r (lastSize H)) (monomialCount (embDim H) (lastDegree H-1)) with hm|hm
  · exact h.higher_modality hd hm
  have hp : 0 < monomialCount (embDim H) (lastDegree H-1) :=
    Nat.choose_pos (by have := h.letters_pos; omega)
  have hn := two_letters h.letters_pos h.positive_last (by omega) h.slots
  have he := Flow.previous_large hn hd
  exact h.loss_exact (l := 1) (by omega) (by omega)

theorem degree_four_strict (hn : 3 ≤ embDim H) (hd : 4 ≤ lastDegree H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have hr : 0 < r := by
    have ht : fiberDimension x < maxFiber H := lt_of_le_of_ne (le_maxFiber x) hx
    rw [h.peak] at ht
    by_contra! hr
    rw [Nat.eq_zero_of_le_zero hr,zero_mul,min_eq_left (Nat.zero_le _)] at ht
    omega
  rcases lt_or_ge (min r (lastSize H)) (monomialCount (embDim H) (lastDegree H-1)) with hm|hm
  · exact h.higher_strict hn hd hr hm k hx
  have he := Flow.previous_strict hn hd
  exact h.loss_strict (l := 1) (by omega) (by omega) k hx

theorem degree_four_dense (hn : 3 ≤ embDim H) (hd : 4 ≤ lastDegree H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_top h.irreducible_classes h.total_dimension,h.generic_gap]
  refine and_iff_right_of_imp fun he ↦ ?_
  by_contra hx
  exact (h.degree_four_strict hn hd k hx).ne he

end FiniteHilbert.Terminal.Shape
