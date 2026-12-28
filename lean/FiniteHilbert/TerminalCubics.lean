import FiniteHilbert.SingleCubic
import FiniteHilbert.AllCubicPlanes
import FiniteHilbert.AllHigherDegrees

/-!
# Exact modality in every terminal degree at least three

For cubics in at least four variables the maximum parameter count
also characterizes the dense conjugacy class of orbits whenever
the ground field leaves enough algebraically independent elements.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem cubic_large_strict (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have ht : fiberDimension x < maxFiber H := lt_of_le_of_ne (le_maxFiber x) hx
  rw [h.peak] at ht
  have hr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul,min_eq_left (Nat.zero_le _)] at ht
    omega
  have := h.positive_last
  rcases show min r (lastSize H) = 1 ∨ 2 ≤ min r (lastSize H) by omega with hm|hm
  · exact h.single_cubic_strict hd hn hm k hx
  exact h.cubic_planes_strict hd hn hm k hx

theorem cubic_modality (hd : lastDegree H = 3) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  by_cases hp : r * lastSize H ≤ embDim H ^ 2
  · exact h.small_exact hp
  have hr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hp
    omega
  have hn := two_letters h.letters_pos h.positive_last hr h.slots
  rcases hn.eq_or_lt with he|he
  · rw [← he,show r * lastSize H + 1 - 2 ^ 2 = r * lastSize H - 3 by omega]
    exact h.binary_modality he.symm
  by_cases hm : 2 ≤ min r (lastSize H)
  · exact h.cubic_planes hd he hm
  have h4 : 4 ≤ embDim H := by
    by_contra! h3
    have hs := h.slots
    obtain en : embDim H = 3 := by omega
    rw [en,hd,show monomialCount 3 3 = 10 from rfl] at hs
    rw [en] at hp
    have := h.positive_last
    rcases show r = 1 ∨ lastSize H = 1 by omega with hv|hv
    · rw [hv,one_mul] at hp
      omega
    rw [hv,mul_one] at hp
    omega
  letI := prime_countable
  refine ⟨h.deficit,(atMost_iff ⊥ _ _).mpr fun x ↦ (count_le_iff _ _).mp ?_⟩
  by_cases hx : x ∈ topLevel H
  · exact h.upper_on_open ⊥ hx
  exact (h.cubic_large_strict hd h4 ⊥ hx).le

theorem degree_three_up (hd : 3 ≤ lastDegree H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases hd.eq_or_lt with e|e
  · exact h.cubic_modality e.symm
  exact h.degree_four_up e

theorem cubic_large_dense (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_top h.irreducible_classes h.total_dimension,h.generic_gap]
  refine and_iff_right_of_imp fun he ↦ ?_
  by_contra hx
  exact (h.cubic_large_strict hd hn k hx).ne he

end FiniteHilbert.Terminal.Shape
