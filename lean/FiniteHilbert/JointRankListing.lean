import FiniteHilbert.BasicRankListings

/-! Select the joint-rank diagram just from its number of classes. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b m r s z a k : ℕ} {x y : Classes [1,n,2]}

theorem joint_listed (h : Fits n b m) (ht : 3*b-2*m ≤ 3) :
    Listed (↥(rankStratum n b m)) (rankTable (rankNumber b m)) := by
  by_cases hsmall : 3*b-2*m ≤ 1
  · obtain ⟨x,hx⟩ := h.unique_class hsmall
    have h1 := (rank_card h ht).symm.trans (Set.ncard_eq_one.mpr ⟨x,hx⟩)
    rw [hx,h1]
    exact singleton_listed x
  rcases h.2.1.eq_or_lt with rfl|hm
  · rw [show rankNumber b b = regularNumber b by
      simp [rankNumber,show 3*b-2*b = b by omega]]
    exact (regular_listed h.1 (by omega)).move (equalRankOrder h.2.2.1)
  rcases (show 3*b-2*m = 2 ∨ 3*b-2*m = 3 by omega) with he|he
  · obtain ⟨e,_⟩ := h.four_diagram hm he
    rw [rankNumber,he,if_pos hm,if_pos ⟨hm,le_rfl⟩]
    exact listed_by (Listing.small rankFour (by decide)) e rfl
  obtain ⟨e,_⟩ := h.seven_diagram hm he
  rw [rankNumber,he,if_pos hm,if_pos ⟨hm,by decide⟩]
  exact listed_by (Listing.small rankSeven (by decide)) e rfl

end FiniteHilbert.Segre.Kronecker
