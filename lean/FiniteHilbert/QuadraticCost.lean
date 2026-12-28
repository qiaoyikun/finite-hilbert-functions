import FiniteHilbert.AmbientMatrix
import FiniteHilbert.RecordEntries
import FiniteHilbert.QuadraticDual
import FiniteHilbert.MatrixRankCost
import HilbertModality.VaryLower

/-!
# The two-to-one parameter bound for a quadratic eigenspace
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

def shiftRank (T : Square n) (t : ℂ) : ℕ :=
  finrank ℂ (LinearMap.range (letters T - (t/2) • 1))

theorem twice (n : ℕ) : 2 * monomialCount n 2 = n^2 + n := by
  rw [mul_comm,Rows.quad_twice,mul_add,mul_one,sq]

theorem matrix_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    2 * (trSize k (Flow.entries T) + 2 * size (letters T - (t/2) • 1) false) +
      shiftRank T t + overlap (letters T - (t/2) • 1) ≤ 4 * monomialCount n 2 + 2 := by
  obtain ⟨Z,hz,hr,hb⟩ := ambient (vectorTransport n) (letters T - (t/2) • 1)
  have he := entries_bound k hz hr
  rw [Module.finrank_pi,Fintype.card_fin] at hb
  unfold shiftRank
  have := twice n
  omega

theorem shifted_cost (k : Subfield ℂ) (T : Square n) (t : ℂ) :
    trSize k (Flow.entries T) + (n - shiftRank T t)^2 ≤ n^2 + 1 := by
  have he := (letters T - (t/2) • 1).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at he
  unfold shiftRank
  rw [Nat.sub_eq_of_eq_add' he.symm]
  have hb := eigenspace_cost k T (t/2)
  rw [Module.End.eigenspace_def] at hb
  exact hb

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem cost (k : Subfield ℂ) (T : Square (embDim H)) (t : ℂ) :
    2 * (trSize k (Flow.entries T) + 2 * finrank ℂ ((induced h T).eigenspace t)) +
      shiftRank T t + overlap (letters T - (t/2) • 1) ≤
      4 * monomialCount (embDim H) (lastDegree H) + 2 := by
  have := matrix_cost k T t
  have := eigenspace_size hd T t h
  have := congrArg (monomialCount (embDim H)) hd
  omega

theorem codim (T : Square (embDim H)) (hT : ¬ Scalar T) (t : ℂ) :
    finrank ℂ ((induced h T).eigenspace t) + embDim H ≤
      monomialCount (embDim H) (lastDegree H) := by
  have he := eigenspace_bound h T hT t
  rw [(forms_size _ _).2] at he
  rwa [show monomialCount (embDim H) (lastDegree H-1) = embDim H by
    rw [hd]; simp [monomialCount]] at he

end FiniteHilbert.Terminal.Quadrics
