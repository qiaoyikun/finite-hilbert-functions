import FiniteHilbert.TerminalSmall

/-!
# The first three modality thresholds in every terminal degree
-/

open HilbertModality
namespace FiniteHilbert.Terminal

variable {n d q r : ℕ}

theorem small_upper (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hs : q+r = monomialCount n d) (hp : r*q ≤ n^2) :
    ModalityAtMost (profile n d q) (r*q + 1 - n^2) := by
  by_cases h : r = 0
  · subst r
    exact strict_upper hn hd hq hs (by rw [mul_zero]; positivity)
  rcases le_total q r with ho|ho
  · exact sorted_upper hn hd hq ho hs ((Nat.mul_comm q r).le.trans hp)
  have he := paired hn hd hq (Nat.pos_of_ne_zero h) hs
  have hu := sorted_upper hn hd (Nat.pos_of_ne_zero h) ho ((Nat.add_comm r q).trans hs) hp
  rw [Nat.mul_comm q r] at hu
  exact fun hm ↦ hu ((he.modality_iff _).mp hm)

namespace Shape
variable {H : HF} (h : Shape H r)
include h

theorem small_exact (hp : r * lastSize H ≤ embDim H ^ 2) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  refine ⟨h.deficit,?_⟩
  have hu := small_upper h.letters_pos h.degree h.positive_last h.slots hp
  rw [← h.profile_eq] at hu
  exact hu

theorem thresholds {m : ℕ} (hm : m ≤ 2) :
    ModalityAtLeast H m ↔ m ≤ r * lastSize H + 1 - embDim H ^ 2 := by
  refine ⟨?_,fun hl ↦ modalityAtLeast_mono hl h.deficit⟩
  intro ha
  by_contra! hg
  exact (h.small_exact (by omega)).2 (modalityAtLeast_mono (by omega) ha)

theorem one_iff : ModalityExactly H 1 ↔ r * lastSize H = embDim H ^ 2 := by
  rw [ModalityExactly,h.thresholds (by decide),h.thresholds (by decide)]
  omega

theorem two_iff : ModalityAtLeast H 2 ↔ embDim H ^ 2 < r * lastSize H := by
  rw [h.thresholds (by decide)]
  omega

end Shape

end FiniteHilbert.Terminal
