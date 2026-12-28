import FiniteHilbert.RepeatedWeight
import FiniteHilbert.ShiftRankSum

/-!
# Simultaneous bounds for two successive quadratic image drops
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem same_weight_cost (k : Subfield ℂ) (T : Square (embDim H)) (t : ℂ) :
    2 * (trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t t) + embDim H ≤
      4 * monomialCount (embDim H) (lastDegree H) + 2 := by
  have hb := cost hd h k T t
  have hr := repeated hd h T t
  have he := rank_identity T t
  have ho := overlap_nullity (letters T - (t/2) • 1)
  omega

theorem two_cost (k : Subfield ℂ) (T : Square (embDim H)) (t s : ℂ) :
    4 * (trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s) + embDim H ≤
      8 * monomialCount (embDim H) (lastDegree H) + 4 := by
  by_cases he : t = s
  · subst s
    have := same_weight_cost hd h k T t
    omega
  have h₁ := cost hd h k T t
  have h₂ := cost hd h k T s
  have hr := rank_sum T he
  have ht := remainder_le (induced h T) t s
  omega

end FiniteHilbert.Terminal.Quadrics
