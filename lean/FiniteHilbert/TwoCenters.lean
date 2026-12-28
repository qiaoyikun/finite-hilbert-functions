import FiniteHilbert.FiniteMirrors
import FiniteHilbert.TwoWeights

/-!
# A strict two-weight inequality from uniqueness of the center

Adding the two ordinary estimates and the two opposite-weight
estimates gives the asserted bound with 3 in place of 2.
Equality would reflect the same finite spectrum about both centers.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem symmetric_spectrum (k : Subfield ℂ) (T : Square (embDim H)) {t : ℂ}
    (he : 4*monomialCount (embDim H) (lastDegree H) + 2 ≤
      2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
        shiftRank T t) : Reflects T t := by
  intro s hs
  by_cases hh : s = t
  · subst s
    rwa [show 2*t-t=t by ring]
  rw [(reflects hd h k T he hh hs).2]
  exact Nat.one_pos

theorem two_centers (hn : 0 < embDim H) (k : Subfield ℂ)
    (T : Square (embDim H)) {t s : ℂ} (hs : s ≠ t) :
    2 * (trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      finrank ℂ ((induced h T).eigenspace s)) + embDim H ≤
      4 * monomialCount (embDim H) (lastDegree H) + 2 := by
  have ht₁ := cost hd h k T t
  have hs₁ := cost hd h k T s
  have ht₂ := opposite_bound hd h k T hs
  have hs₂ := opposite_bound hd h k T hs.symm
  have ht₃ := mult_rank T t
  have hs₃ := mult_rank T s
  by_contra! he
  apply hs
  exact center_unique T hn (symmetric_spectrum hd h k T (by omega))
    (symmetric_spectrum hd h k T (by omega))

theorem adjacent_cost (hn : 0 < embDim H) (k : Subfield ℂ)
    (T : Square (embDim H)) (t s : ℂ) :
    2 * (trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s) + embDim H ≤
      4 * monomialCount (embDim H) (lastDegree H) + 2 := by
  by_cases hs : s = t
  · subst s
    exact same_weight_cost hd h k T t
  have := two_centers hd h hn k T hs
  have := remainder_le (induced h T) t s
  omega

end FiniteHilbert.Terminal.Quadrics
