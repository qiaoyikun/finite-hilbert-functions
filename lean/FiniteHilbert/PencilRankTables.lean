import FiniteHilbert.TransportListing
import FiniteHilbert.ExactRankCoverCounts
import FiniteHilbert.JointRankCoverCounts

/-! Seven executable diagrams for nonempty finite rank strata. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b m r s z a k : ℕ} {x y : Classes [1,n,2]}

def oneListing : Listing (Fin 1) :=
  Listing.chain (fun _ ↦ .inr "scalar") (fun _ _ _ ↦ Subsingleton.elim _ _)

def twoListing : Listing (Fin 2) :=
  Listing.chain ![.inr "double",.inr "simple"] (by intro i j; revert i j; decide)

def rankTable : ℕ → Table
  | 1 => oneListing.table
  | 2 => twoListing.table
  | 3 => (Listing.small rankThree (by decide)).table
  | 4 => (Listing.small rankFour (by decide)).table
  | 5 => (Listing.small regularFive (by decide)).table
  | 6 => (Listing.small rankSix (by decide)).table
  | 7 => (Listing.small rankSeven (by decide)).table
  | _ => []

theorem rank_sizes : (List.range 7).map (fun i ↦ sizes (rankTable (i+1))) =
    [(1,0),(2,1),(3,2),(4,3),(5,5),(6,6),(7,7)] := by decide

end FiniteHilbert.Segre.Kronecker
