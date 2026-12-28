import FiniteHilbert.TwoQuadrics
import FiniteHilbert.DualKernelBound

/-!
# The first two image drops on quadrics in arbitrary dimension
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem two_drops (k : Subfield ℂ) (T : Square (embDim H)) (t s : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s ≤ (embDim H)^2 + (if t = s then 1 else 2) := by
  split_ifs with he
  · subst s
    exact repeated_cost hd h k T t
  exact (Nat.add_le_add_left (remainder_le _ _ _) _).trans (distinct_cost hd h k T he)

theorem one_drop (k : Subfield ℂ) (T : Square (embDim H)) (hT : ¬ Scalar T) (t : ℂ) :
    trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t) ≤
      2*monomialCount (embDim H) (lastDegree H) := by
  have := cost hd h k T t
  have : 0 < shiftRank T t := rank_pos hT _
  omega

theorem quadratic_drops (k : Subfield ℂ) (T : Square (embDim H)) (hT : ¬ Scalar T)
    (hn : 4 ≤ embDim H) (t s : ℂ) :
    let u := finrank ℂ ((induced h T).eigenspace t)
    let v := remainder (induced h T) t s
    trSize k (Flow.entries T) + max (2*u) (u+v+2) ≤
      2*monomialCount (embDim H) (lastDegree H) := by
  have := one_drop hd h k T hT t
  have := two_drops hd h k T t s
  have he := twice (embDim H)
  have := congrArg (monomialCount (embDim H)) hd
  dsimp only
  rw [max_def]
  split_ifs at * <;> omega

end FiniteHilbert.Terminal.Quadrics
