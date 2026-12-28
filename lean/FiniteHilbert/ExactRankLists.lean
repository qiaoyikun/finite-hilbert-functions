import FiniteHilbert.UniqueRankStratum
import FiniteHilbert.EqualRankOrder
import FiniteHilbert.NormalRankSpectrum

/-! Use the two neighboring index lists for exact normal ranks two and three. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

theorem full_rank_set (n : ℕ) : exactRank n n = rankStratum n n n := by
  ext x
  change normalRank x = n ↔ normalRank x = n ∧ activeDim x = n
  have := active_le x
  have := normal_active x
  omega

theorem exact_split (n : ℕ) (hf : b ≤ 3) :
    exactRank n b = rankStratum n b b ∪ rankStratum n b (b+1) := by
  ext x
  change normalRank x = b ↔
    (normalRank x = b ∧ activeDim x = b) ∨ (normalRank x = b ∧ activeDim x = b+1)
  have := normal_active x
  have := active_bound x
  omega

def exactPrefix (n b : ℕ) := List.replicate (n-b-1) 0

theorem exact_pair_lists (hn : b < n) (hd : b = r+2) (hr : r ≤ 1) :
    n = b + blockSize (exactPrefix n b ++ [0]) ∧
    exactRank n b =
      indexSet n (exactPrefix n b ++ [0]) b ∪ indexSet n (exactPrefix n b ++ [1]) r := by
  have hp : exactPrefix n b ++ [0] = List.replicate (n-b) 0 := by
    rw [exactPrefix,← List.replicate_one,← List.replicate_add,show n-b-1+1 = n-b by omega]
  have h : Fits n b (b+1) := by unfold Fits; omega
  rw [hp,exact_split n (by omega),equal_rank_set hn.le,h.unique_list (by omega)]
  constructor
  · simp only [cost_eq,List.length_replicate,List.sum_replicate,smul_zero]
    omega
  rw [show 3*b-2*(b+1) = r by omega,shortIndices,show n-(b+1) = n-b-1 by omega,
    show b+1-b = 1 by omega]
  rfl

end FiniteHilbert.Segre.Kronecker
