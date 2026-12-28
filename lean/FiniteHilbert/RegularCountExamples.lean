import FiniteHilbert.SimplePencilCalculator
import FiniteHilbert.SimpleSmallCounts

/-! Kernel-checked counts for the small diagrams in the supplement. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m k i N : ℕ} {prev : Array ℕ}
open Four
variable {u : Vec n} {x : Classes [1,n,2]}

set_option maxHeartbeats 800000 in
theorem small_diagrams :
    (List.range' 2 9).map simpleStats =
      [(2,1),(5,5),(8,9),(12,15),(18,25),(26,40),(37,60),(52,91),(72,133)] := by
  decide

theorem generic_numbers (t : Parameter) :
    (regularBelow (generic t)).ncard = 8 ∧ inside (regularBelow (generic t)) = 9 := by
  have h := simpleStats_spec (by decide : 2 ≤ 4) (roots_of_parameter t).choose_spec.1
    (simple_represents (roots_of_parameter t).choose_spec.1)
  have h₄ : simpleStats 4 = (8,9) := by decide
  exact Prod.mk.inj (h.symm.trans h₄)

theorem three_three_numbers :
    let x := cyclicPair (by decide : 0 < 3) (by decide : 3 < 6)
    (regularBelow x).ncard = 16 ∧ inside (regularBelow x) = 23 := by
  have h := pairStats_spec (by decide : 0 < 3) (by decide : 3 < 6)
  exact Prod.mk.inj (h.symm.trans (by decide : pairStats 6 3 = (16,23)))

end FiniteHilbert.Segre.Collision
