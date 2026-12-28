import FiniteHilbert.DenseDegrees

/-! The multiplicity partition from first and second differences of the gcd degrees. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


variable [DecidableEq K]

/-- Number of roots of multiplicity strictly larger than i. -/
def gap (D : List ℕ) (i : ℕ) := D.getD i 0 - D.getD (i+1) 0

/-- Number of roots with multiplicity exactly j, for positive j. -/
def blocks (D : List ℕ) (j : ℕ) := gap D (j-1) - gap D j

theorem gap_eq (h : Reads φ n a p) (hp : p ≠ 0) (hi : i ≤ n) :
    gap (degrees n (n+2) a) i =
      (p.roots.toFinset.filter fun z ↦ i < rootMultiplicity z p).card := by
  rw [gap,degrees_sum h hp (by omega),degrees_sum h hp (by omega),Finset.card_filter,
    ← Finset.sum_tsub_distrib _ (by intro z _; omega)]
  apply Finset.sum_congr rfl
  intro z _
  split <;> omega

theorem gap_zero (h : Reads φ n a p) (hp : p ≠ 0) :
    gap (degrees n (n+2) a) 0 = p.roots.toFinset.card := by
  rw [gap_eq h hp (Nat.zero_le n)]
  congr 1
  exact Finset.filter_true_of_mem fun z hz ↦ by
    rw [← count_roots,Multiset.count_pos]
    simpa using hz

theorem blocks_eq (h : Reads φ n a p) (hp : p ≠ 0) (hj : 0 < j) (hn : j ≤ n) :
    blocks (degrees n (n+2) a) j =
      (p.roots.toFinset.filter fun z ↦ rootMultiplicity z p = j).card := by
  rw [blocks,gap_eq h hp (by omega),gap_eq h hp hn,Finset.card_filter,Finset.card_filter,
    Finset.card_filter,← Finset.sum_tsub_distrib _ (by intro z _; split_ifs <;> omega)]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> omega

end FiniteHilbert.Dense
