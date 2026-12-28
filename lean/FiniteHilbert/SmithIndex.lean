import FiniteHilbert.SmithCutoff
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Associated

/-! The index is the degree of the product of the Smith coefficients. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {L : Submodule K[X] (Col K n)} {j : ℕ}

theorem Cutoff.sum (h : Cutoff L j) (b : Basis (Fin n) K[X] (Col K n)) :
    finrank K (Col K n ⧸ L) =
      ∑ i, (Submodule.smithNormalFormCoeffs b h.rank i).natDegree := by
  let d := Submodule.smithNormalFormCoeffs b h.rank
  have hn : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h.rank
  letI : ∀ i, FiniteDimensional K (K[X] ⧸ Ideal.span ({d i} : Set K[X])) :=
    fun i ↦ PowerBasis.finite (AdjoinRoot.powerBasis (hn i))
  rw [Submodule.finrank_quotient_eq_sum K b h.rank]
  exact Finset.sum_congr rfl fun i _ ↦ (AdjoinRoot.powerBasis (hn i)).finrank

theorem Cutoff.product (h : Cutoff L j) (b : Basis (Fin n) K[X] (Col K n)) :
    Associated (∏ i, Submodule.smithNormalFormCoeffs b h.rank i)
      (X ^ finrank K (Col K n ⧸ L)) := by
  rw [h.sum b,← Finset.prod_pow_eq_pow_sum]
  exact Associated.prod _ _ _ fun i _ ↦ associated_power (h.divides b i)

end FiniteHilbert.PencilIndex
