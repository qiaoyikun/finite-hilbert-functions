import FiniteHilbert.SymmetryTotals
import FiniteHilbert.SymmetryHistogram

/-!
# Length calculator for finite order isomorphisms

The one Pascal search is shared by the finite-type count and the
multiplicity of the one-point order. No coefficient lists are formed.
-/

open HilbertModality.Counts
namespace FiniteHilbert.Symmetry

structure Totals where
  functions : ℕ
  orders : ℕ
  rigid : ℕ
  two : ℕ
  eight : ℕ
  onOrders : ℕ
  onFunctions : ℕ
  matchedPairs : ℕ
  isomorphisms : ℕ
  deriving DecidableEq, Repr

def byLength (l : ℕ) : Totals :=
  let b := (Pascal.entries l).card
  let f := plain l + b + squareCount l
  let u := OrderShape.count l
  let m := if l = 1 then 1 else b + trivialCount l
  let d := correction l 2
  let t := if 12 ≤ l then 1 else 0
  let a := residual m + if l = 7 then 2 else if l = 9 then 6 else 0
  let p := 3*f + a - 2*u
  ⟨f,u,f-(d+t),d,t,u + correction l 8,f + correction l 9,p,p + correction l 11⟩

theorem byLength_correct (l : ℕ) : byLength l =
    ⟨Length.num l,Nat.card (OrderShape.Types l),histogram l 1,histogram l 2,histogram l 8,
      distinctTotal l,autTotal l,(matching l).card,isoTotal l⟩ := by
  have e : 3 * Length.num l + pairAdjustment l - 2 * OrderShape.count l =
      (matching l).card := by rw [matching_card,← pairs_eq,Nat.add_sub_cancel]
  rw [byLength,Pascal.entries_card,rigid_count,twice,eightfold,distinct_total,aut_total,
    iso_total,OrderShape.count_types]
  have h : plain l + ordered l + squareCount l = Length.num l := (Length.num_eq l).symm
  rw [h]
  unfold pairAdjustment onePoint at e
  rw [e]

end FiniteHilbert.Symmetry
