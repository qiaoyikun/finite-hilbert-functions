import FiniteHilbert.KernelPartition
import FiniteHilbert.SmallResidual
import FiniteHilbert.ImageInKernel
import FiniteHilbert.RepeatedWeight

/-!
# Four letters with a multiple eigenvalue

A weight within one unit of the one-weight bound must itself
have at least two letters at its center. Two such centers are
incompatible, and a repeat would force a square-zero shift.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem big_center (k : Subfield ℂ) (T : Square (embDim H)) (hn : embDim H = 4)
    (hb : ∃ b, 2 ≤ mult T b) (t : ℂ)
    (he : 19 ≤ trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) :
    2 ≤ mult T t := by
  obtain ⟨b,hb⟩ := hb
  by_cases hh : b = t
  · rwa [← hh]
  have hs : monomialCount (embDim H) (lastDegree H) = 10 := by rw [hn,hd]; rfl
  have := opposite_bound hd h k T hh
  have := mult_rank T t
  omega

theorem one_large (k : Subfield ℂ) (T : Square (embDim H)) (hn : embDim H = 4)
    {t : ℂ} (ht : 2 ≤ mult T t)
    (he : 19 ≤ trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t))
    {s : ℂ} (hh : s ≠ t) : mult T s ≤ 1 := by
  by_contra! hm
  have hs : monomialCount (embDim H) (lastDegree H) = 10 := by rw [hn,hd]; rfl
  have hw := mult_le T hh
  have ha := mult_third T hh
    (show s ≠ 2*t-s by intro e; exact hh (by linear_combination e/2))
    (show t ≠ 2*t-s by intro e; exact hh (by linear_combination e)) (by omega)
  have hb := mirror_cost hd h k T hh
  rw [ha,show mult T s = 2 by omega] at hb
  omega

theorem large_repeat (k : Subfield ℂ) (T : Square (embDim H)) (hn : embDim H = 4)
    {t : ℂ} (ht : 2 ≤ mult T t) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t t ≤ 18 := by
  have hs : monomialCount (embDim H) (lastDegree H) = 10 := by rw [hn,hd]; rfl
  have hc := cost hd h k T t
  have hr := repeated hd h T t
  have hi := mult_rank T t
  have ho : overlap (letters T - (t/2) • 1) ≤ shiftRank T t := overlap_rank _
  change remainder (induced h T) t t + mult T t ≤ _ at hr
  by_contra! hh
  have hm : mult T t = 2 := by omega
  have hu := two_at_center hd h hn T t hm
  have he := square_zero_record k T t (by omega)
  rw [hm,show shiftRank T t = 2 by omega] at he
  omega

end FiniteHilbert.Terminal.Quadrics
