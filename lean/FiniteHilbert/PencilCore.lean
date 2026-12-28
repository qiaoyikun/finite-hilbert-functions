import FiniteHilbert.NineSingular

/-! A finite order with twenty-one labels. The algebra comparisons are proved separately. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

set_option maxHeartbeats 2500000 in
def coreOrder : SmallOrder 21 where
  name := !["R0","R1","R2","R3","R4","R5","R6","R7","R8","R9","R10","R11",
    "D","E0","E1","E2","E3","E4","E5","E6","E7"]
  below := ![
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
    [4,5,7,9,10,11,12,13,14,15,16,17,18,19,20],
    [4,6,7,8,10,11,12,13,14,15,16,17,18,19,20],
    [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
    [7,10,11,12,13,14,15,16,17,18,19,20],
    [7,9,10,11,12,13,14,15,16,17,18,19,20],
    [7,8,10,11,12,13,14,15,16,17,18,19,20],
    [10,11,12,13,14,15,16,17,18,19,20],
    [10,11,13,14,15,16,17,18,19,20],
    [11,15,17,19,20],
    [11,14,15,16,17,18,19,20],
    [15,17,19,20],
    [14,15,16,17,18,19,20],
    [14,15,16,17,18,19,20],
    [15,16,17,18,19,20],
    [17,19,20],
    [17,18,19,20],
    [19,20],
    [20],
    [20],
    []]
  children := ![
    [1,2,3],[4,5],[4,6],[5,6],[7],[7,9],[7,8],[10,12,13],[10,13],[11],[11,14],[15],
    [14],[14],[15,16],[17],[17,18],[19],[20],[20],[]]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem core_counts :
    Nat.card coreOrder.Vertex = 21 ∧ coverCount coreOrder.Vertex = 33 :=
  ⟨coreOrder.vertices,coreOrder.covers.trans (by decide)⟩

def reg (i : Fin 12) : Fin 21 := Fin.castAdd 9 i
def sing (i : Fin 9) : Fin 21 := Fin.natAdd 12 i

def Under (i j : Fin 21) := i = j ∨ i ∈ coreOrder.below j

instance (i j : Fin 21) : Decidable (Under i j) := by unfold Under; infer_instance

theorem under_iff (i j) : Under i j ↔ coreOrder.enum i ≤ coreOrder.enum j := Iff.rfl

theorem strict_iff (i j : Fin 21) :
    coreOrder.enum i < coreOrder.enum j ↔ i ∈ coreOrder.below j :=
  coreOrder.lt_iff _ _

theorem sing_under (i j : Fin 9) :
    Under (sing i) (sing j) ↔
      SingularPencil.FourVariables.nine.enum i ≤ SingularPencil.FourVariables.nine.enum j := by
  change Under _ _ ↔ i = j ∨ i ∈ SingularPencil.FourVariables.nine.below j
  revert i j
  decide

end FiniteHilbert.Segre.Four
