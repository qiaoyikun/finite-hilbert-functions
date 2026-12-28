import FiniteHilbert.BasicRankListings

/-! Select the exact normal-rank diagram from its count. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b m r s z a k : ℕ} {x y : Classes [1,n,2]}

theorem exact_listed (hb : 2 ≤ b) (hn : b ≤ n) (hf : b ≤ 3) :
    Listed (↥(exactRank n b)) (rankTable (regularNumber b + if b < n then 1 else 0)) := by
  rcases hn.eq_or_lt with rfl|h
  · rw [full_rank_set,if_neg (lt_irrefl _),add_zero]
    exact (regular_listed hb hf).move (equalRankOrder le_rfl)
  rw [if_pos h]
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl
  · obtain ⟨e,_⟩ := exact_two_diagram h
    exact listed_by (Listing.small rankThree (by decide)) e rfl
  obtain ⟨e,_⟩ := exact_three_diagram h
  exact listed_by (Listing.small rankSix (by decide)) e rfl

end FiniteHilbert.Segre.Kronecker
