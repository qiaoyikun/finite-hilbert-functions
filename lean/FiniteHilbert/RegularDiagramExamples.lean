import FiniteHilbert.RegularDiagramCalculator

/-! Concrete adjacency rows, including a collapse of the two symmetric moves. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

theorem equal_pair_row :
    lowerKeys 6 (topKey 6 3) = [.one [6],.duo [2,1] [3]] := by decide

theorem unequal_pair_row :
    lowerKeys 6 (.duo [2,1] [3]) =
      [.one [5,1],.duo [1,1,1] [3],.duo [2,1] [2,1]] := by decide

theorem two_rows : regularRows 2 (simpleKeys 2) =
    [(.duo [1] [1],[.one [2]]),(.one [2],[])] := by decide

theorem four_rows : keySizes 4 (simpleKeys 4) = (8,9) := by decide

theorem equal_pair_sizes : keySizes 6 (cyclicKeys 6 3) = (16,23) :=
  (cyclicDiagram_correct (by decide : 0 < 3) (by decide : 3 < 6)).2.2.1.trans
    (by decide : pairStats 6 3 = (16,23))

end FiniteHilbert.Segre.Collision
