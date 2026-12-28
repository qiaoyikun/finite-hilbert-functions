import FiniteHilbert.OperatorCriterion
import FiniteHilbert.RestrictionNumbers

/-!
# Using the hyperplane estimate at any smaller dimension

For cubics one always takes j = 2 as soon as both dimensions
are at least two. For higher degrees j = 1 suffices.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal

variable {H : HF} {r j b : ℕ}

theorem restriction_test (hj : embDim H ^ 2 + j^2 ≤
    j * monomialCount (embDim H) (lastDegree H-1) + j + b) : OperatorTest H j b := by
  intro hd T ht t
  have hh := Flow.eigenspace_bound hd T ht t
  rw [(Flow.forms_size _ _).2] at hh
  have he := Nat.mul_le_mul_left j hh
  rw [mul_add] at he
  have hc := (trSize_le ⊥ (Flow.entries_finite T)).trans (Flow.entries_size T)
  omega

theorem degree_four_test (hd : 4 ≤ lastDegree H) (hn : 2 ≤ embDim H) :
    OperatorTest H 1 0 := by
  apply restriction_test
  rw [one_pow,one_mul]
  have := Flow.previous_large hn hd
  omega

theorem two_cubics_test (hd : lastDegree H = 3) (hn : 2 ≤ embDim H) :
    OperatorTest H 2 0 := by
  apply restriction_test
  rw [hd,show 3-1 = (2 : ℕ) by rfl,mul_comm 2,Rows.quad_twice,mul_add,mul_one,← sq]
  omega

namespace Shape
variable (h : Shape H r)
include h

theorem higher_all_strict (hd : 4 ≤ lastDegree H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have hm := h.off_positive hx
  have hn := two_letters h.letters_pos h.positive_last (by omega) h.slots
  exact h.test_strict (degree_four_test hd hn) hm k hx

theorem two_cubics_strict (hd : lastDegree H = 3) (hm : 2 ≤ min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have hn := two_letters h.letters_pos h.positive_last (by omega) h.slots
  exact h.test_strict (two_cubics_test hd hn) hm k hx

end Shape

end FiniteHilbert.Terminal
