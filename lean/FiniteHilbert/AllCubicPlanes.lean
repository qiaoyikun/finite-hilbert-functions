import FiniteHilbert.CubicRestriction
import FiniteHilbert.TerminalLoss

/-!
# Cubic equations with at least two dimensions on each side

The two-step estimate covers the dimensions not reached by restriction.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem cubic_planes (hd : lastDegree H = 3) (hn : 3 ≤ embDim H)
    (hm : 2 ≤ min r (lastSize H)) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  by_cases hl : min r (lastSize H) + 2 ≤ monomialCount (embDim H) 2
  · exact h.cubic_restriction hd hn hm hl
  have ht := Rows.quad_twice (embDim H)
  rw [mul_add,mul_one,← sq] at ht
  apply h.loss_exact (l := 2)
  · rw [hd,show 3-1 = (2 : ℕ) by rfl]
    have : 9 ≤ embDim H ^ 2 := by nlinarith
    omega
  omega

theorem cubic_planes_strict (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (hm : 2 ≤ min r (lastSize H)) (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  by_cases hl : min r (lastSize H) + 2 ≤ monomialCount (embDim H) 2
  · exact h.cubic_strict hd hn hm hl k hx
  have ht := Rows.quad_twice (embDim H)
  rw [mul_add,mul_one,← sq] at ht
  refine h.loss_strict (l := 2) ?_ ?_ k hx
  · rw [hd,show 3-1 = (2 : ℕ) by rfl]
    have : 16 ≤ embDim H ^ 2 := by nlinarith
    omega
  omega

theorem cubic_planes_dense (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (hm : 2 ≤ min r (lastSize H)) (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_top h.irreducible_classes h.total_dimension,h.generic_gap]
  refine and_iff_right_of_imp fun he ↦ ?_
  by_contra hx
  exact (h.cubic_planes_strict hd hn hm k hx).ne he

end FiniteHilbert.Terminal.Shape
