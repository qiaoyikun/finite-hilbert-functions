import FiniteHilbert.CubicTest
import FiniteHilbert.RestrictionTest
import FiniteHilbert.TerminalFiniteOrders

/-!
# The full higher-degree formula without a modality-one upper bound

Use j = 1 for cubics on at least three letters and for every
higher degree. The binary cubic pencil takes j = 2.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem higher_test (hd : 3 ≤ lastDegree H) (hp : embDim H ^ 2 ≤ r * lastSize H) :
    ∃ j, OperatorTest H j 0 ∧ j ≤ min r (lastSize H) := by
  have hn2 : 0 < embDim H ^ 2 := pow_pos h.letters_pos _
  have hr := Nat.pos_of_ne_zero (show r ≠ 0 by
    rintro rfl
    rw [zero_mul] at hp
    omega)
  have hm : 1 ≤ min r (lastSize H) := le_min hr h.positive_last
  have hn := two_letters h.letters_pos h.positive_last hr h.slots
  rcases hd.eq_or_lt with he|he
  · rcases hn.eq_or_lt with h2|h3
    · refine ⟨2,two_cubics_test he.symm hn,?_⟩
      have hs := h.slots
      rw [← h2,← he,show monomialCount 2 3 = 4 from rfl] at hs
      rw [← h2] at hp
      by_contra! hm'
      rcases show r = 1 ∨ lastSize H = 1 by omega with h1|h1
      · rw [h1,one_mul] at hp
        omega
      rw [h1,mul_one] at hp
      omega
    exact ⟨1,all_cubic_test he.symm h3,hm⟩
  exact ⟨1,degree_four_test he hn,hm⟩

theorem higher_formula (hd : 3 ≤ lastDegree H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases lt_or_ge (r * lastSize H) (embDim H ^ 2) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp]
    exact h.zero_iff.mpr hp
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_exact ht hj (by decide)

theorem higher_boundary (hd : 3 ≤ lastDegree H) (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_strict ht hj k hx

theorem higher_dense (hd : 3 ≤ lastDegree H) (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  obtain ⟨j,ht,hj⟩ := h.higher_test hd hp
  exact h.test_dense ht hj k x

end FiniteHilbert.Terminal.Shape
