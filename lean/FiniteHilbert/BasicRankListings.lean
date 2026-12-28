import FiniteHilbert.PencilRankTables

/-! Realize the singleton, binary and ternary tables on their class orders. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b m r s z a k : ℕ} {x y : Classes [1,n,2]}

theorem singleton_listed {D : HF} (x : Classes D) :
    Listed (↥({x} : Set (Classes D))) (rankTable 1) := by
  exact listed_by oneListing (OrderIso.ofUnique _ _) rfl

theorem regular_listed (hb : 2 ≤ b) (hf : b ≤ 3) :
    Listed (RegularClasses b) (rankTable (regularNumber b)) := by
  rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
  · exact listed_by twoListing regularBinary rfl
  exact listed_by (Listing.small regularFive (by decide)) regularTernary rfl

end FiniteHilbert.Segre.Kronecker
