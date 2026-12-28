import FiniteHilbert.TerminalHyperplane
import FiniteHilbert.GenericClasses

/-!
# A numerical criterion for exact modality

Write m = min(r,q) and R for the dimension in degree d-1.
If m(R-m) ≥ n²-1, no smaller orbit can contribute more than the
generic dimension difference. A strict inequality excludes ties too.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem restriction_upper :
    ModalityAtMost H (max (r * lastSize H + 1 - embDim H ^ 2)
      (min r (lastSize H) * (monomialCount (embDim H) (lastDegree H) -
        monomialCount (embDim H) (lastDegree H - 1)))) := by
  letI := prime_countable
  apply (atMost_iff ⊥ _ _).mpr
  intro x
  apply (count_le_iff _ _).mp
  by_cases hx : x ∈ topLevel H
  · exact le_max_of_le_left (h.upper_on_open ⊥ hx)
  exact le_max_of_le_right (h.off_top_count ⊥ hx)

theorem restriction_exact
    (hc : embDim H ^ 2 + min r (lastSize H)^2 ≤
      min r (lastSize H) * monomialCount (embDim H) (lastDegree H - 1) + 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  letI := prime_countable
  refine ⟨h.deficit,(atMost_iff ⊥ _ _).mpr fun x ↦ (count_le_iff _ _).mp ?_⟩
  by_cases hx : x ∈ topLevel H
  · exact h.upper_on_open ⊥ hx
  have := h.restriction_bound ⊥ hx
  omega

theorem restriction_strict
    (hc : embDim H ^ 2 + min r (lastSize H)^2 ≤
      min r (lastSize H) * monomialCount (embDim H) (lastDegree H - 1))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have := h.restriction_bound k hx
  omega

theorem restriction_dense
    (hc : embDim H ^ 2 + min r (lastSize H)^2 ≤
      min r (lastSize H) * monomialCount (embDim H) (lastDegree H - 1))
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [dense_top h.irreducible_classes h.total_dimension,h.generic_gap]
  exact and_iff_right_of_imp fun he ↦ by
    by_contra hx
    exact (h.restriction_strict hc k hx).ne he

end FiniteHilbert.Terminal.Shape
