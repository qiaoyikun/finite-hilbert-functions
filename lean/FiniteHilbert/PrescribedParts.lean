import FiniteHilbert.PartitionLayerCounts

/-! Remove a fixed multiset of positive parts and count the remaining partitions. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n m k : ℕ} {D : Multiset ℕ}

def shiftCount (n s : ℕ) := if s ≤ n then partCount (n-s) else 0

abbrev Containing (n : ℕ) (D : Multiset ℕ) := {P : Nat.Partition n // D ≤ P.parts}

theorem containing_sum (P : Containing n D) :
    (P.val.parts - D).sum + D.sum = n := by
  rw [← Multiset.sum_add,Multiset.sub_add_cancel P.property,P.val.parts_sum]

def addParts (hd : ∀ i ∈ D, 0 < i) (h : D.sum ≤ n) :
    Nat.Partition (n-D.sum) → Containing n D := fun P ↦
  ⟨⟨P.parts+D,fun hi ↦ (Multiset.mem_add.mp hi).elim (fun hz ↦ P.parts_pos hz) (hd _),
      by rw [Multiset.sum_add,P.parts_sum,Nat.sub_add_cancel h]⟩,Multiset.le_add_left _ _⟩

theorem addParts_bijective (hd : ∀ i ∈ D, 0 < i) (h : D.sum ≤ n) :
    Function.Bijective (addParts hd h) := by
  constructor
  · intro P Q he
    exact Nat.Partition.ext (add_right_cancel
      (show P.parts+D = Q.parts+D from congrArg (fun T ↦ T.val.parts) he))
  intro T
  have hs := containing_sum T
  let P : Nat.Partition (n-D.sum) :=
    ⟨T.val.parts-D,
      fun hi ↦ T.val.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),by omega⟩
  exact ⟨P,Subtype.ext (Nat.Partition.ext (Multiset.sub_add_cancel T.property))⟩

theorem prescribed_count (n : ℕ) (hd : ∀ i ∈ D, 0 < i) :
    Nat.card (Containing n D) = shiftCount n D.sum := by
  rw [shiftCount]
  split
  · rename_i h
    exact (Nat.card_congr (Equiv.ofBijective _ (addParts_bijective hd h)).symm).trans
      Nat.card_eq_fintype_card
  rename_i h
  exact Nat.card_eq_zero.mpr (.inl ⟨fun T ↦ by have := containing_sum T; omega⟩)

end FiniteHilbert.Segre.Collision
