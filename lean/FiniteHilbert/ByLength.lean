import FiniteHilbert.Pascal
import FiniteHilbert.LengthComponents
import FiniteHilbert.LengthSums
import FiniteHilbert.LengthTotals
import HilbertModality.CountAtMostOne

/-!
# Exact counts at one length without enumerating the functions

Components, vertices and arrows are summed within each fixed function
of finite type. All three function counts include the initial coefficient 1.
-/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Calculator

structure Totals where
  finite : ℕ
  one : ℕ
  atMostOne : ℕ
  classes : ℕ
  covers : ℕ
  components : ℕ
  deriving Repr, DecidableEq

private def binomialTwo (n : ℕ) := n*(n-1)/2

private def chainPart (l : ℕ) :=
  (binomialTwo (l-1) - 1,binomialTwo (l-2))

private def trianglePart (q : ℕ) :=
  ((q+1)*(q+2)*(q+6)/6 - 2,(q+1)*(q+2)*(q+3)/3 - q - 2)

open Length in
def byLength (l : ℕ) : Totals :=
  let b := (Pascal.entries l).card
  let n := plain l + b + squareCount l
  let m := numOne l
  let w := chainPart l + trianglePart ((l-3)/4) + remainingRows l b
  ⟨n,m,n+m,w.1,w.2,n + if 7 ≤ l then 1 else 0⟩

private theorem chain_eq (l : ℕ) : chainPart l = Length.chainSum l := by
  by_cases h : 3 ≤ l
  · obtain ⟨ha,hb⟩ := Length.chain_sums h
    rw [chainPart,binomialTwo,binomialTwo,← Nat.choose_two_right,← Nat.choose_two_right,
      ← ha,← hb,Nat.add_sub_cancel]
  interval_cases l <;> decide

private theorem triangle_eq (q : ℕ) : trianglePart q = Length.triangleSum q := by
  obtain ⟨ha,hb⟩ := Length.triangle_identity q
  apply Prod.ext <;> simp only [trianglePart] <;> omega

open Length in
/-- Correct for all lengths including zero and the small exceptional values. -/
theorem byLength_correct (l : ℕ) :
    byLength l = ⟨num l,g l,a l,vertices l,covers l,components l⟩ := by
  have h := exact_totals l
  rw [totals_eq] at h
  have hs : chainPart l + trianglePart ((l-3)/4) + remainingRows l (ordered l) =
      (vertices l,covers l) := by
    rw [chain_eq,triangle_eq]
    exact h.symm
  rw [byLength,Pascal.entries_card]
  change Totals.mk (numFinite l) _ (numFinite l + _) _ _
    (numFinite l + if 7 ≤ l then 1 else 0) = _
  rw [hs,← num_eq,← g_eq,exact_components,a_eq,num_f]

end FiniteHilbert.Calculator
