import FiniteHilbert.OneKeyList
import FiniteHilbert.PartitionChildren

/-! Direct outgoing lists on partition keys, invariant under exchange of the two roots. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {z w : RegKey}

def nextPairs (l k : List ℕ) : List RegKey :=
  (children l).map (fun j ↦ pairKey j k) ++ (children k).map (pairKey l)

def topKey (n m : ℕ) := pairKey [m] [n-m]

def lowerKeys (n : ℕ) : RegKey → List RegKey
  | .simple => [topKey n 1]
  | .one l => asSingles n (children l)
  | .duo l k => (.one (addRows l k) :: nextPairs l k).dedup

theorem lowerKeys_nodup (n : ℕ) (z : RegKey) : (lowerKeys n z).Nodup := by
  cases z with
  | simple => simp [lowerKeys]
  | one l => exact singles_nodup (children_nodup l) n
  | duo l k => exact List.nodup_dedup _

theorem addRows_comm (l k : List ℕ) : addRows l k = addRows k l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons i l ih =>
    cases k with
    | nil => rfl
    | cons j k => rw [addRows,addRows,add_comm i,ih]

theorem nextPairs_comm : z ∈ nextPairs l k ↔ z ∈ nextPairs k l := by
  simp only [nextPairs,List.mem_append,List.mem_map]
  rw [or_comm]
  simp only [pairKey_comm k,pairKey_comm l]

theorem lower_pair (n : ℕ) : z ∈ lowerKeys n (pairKey l k) ↔
    z = RegKey.one (addRows l k) ∨ z ∈ nextPairs l k := by
  rcases le_total l k with e|e
  · simp only [pairKey,min_eq_left e,max_eq_right e,lowerKeys,List.mem_dedup,List.mem_cons]
  simp only [pairKey,min_eq_right e,max_eq_left e,lowerKeys,List.mem_dedup,List.mem_cons]
  rw [addRows_comm k,nextPairs_comm]

end FiniteHilbert.Segre.Collision
