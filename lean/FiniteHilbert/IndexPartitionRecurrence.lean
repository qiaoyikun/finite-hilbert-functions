import FiniteHilbert.IndexColumn

/-! Split the partitions by whether they use the last allowed part. -/
namespace FiniteHilbert.Segre.Kronecker

open BinaryForms.Exact
variable {L M : List ℕ} {c d : ℕ}

theorem fullLength_add (c d : ℕ) :
    (fullLength c (d+c)).card = (indexPartitions c d).card := by
  symm
  refine Finset.card_bij (fun L _ ↦ addColumn c L) (fun _ ↦ addColumn_mem) ?_ ?_
  · intro L h M g he
    have hall : pad c L = pad c M := List.map_injective_iff.mpr Nat.succ_injective he
    exact pad_unique h g (hall ▸ List.Perm.refl _)
  intro L h
  obtain ⟨M,g,he⟩ := removeColumn h
  exact ⟨M,g,he⟩

theorem fullLength_card (c d : ℕ) : (fullLength c d).card =
    if c ≤ d then (indexPartitions c (d-c)).card else 0 := by
  split
  · rename_i h
    exact (congrArg (fun i ↦ (fullLength c i).card) (Nat.sub_add_cancel h).symm).trans
      (fullLength_add c (d-c))
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro L h
  obtain ⟨hv,hl⟩ := mem_fullLength.mp h
  have := List.length_le_sum_of_one_le L hv.positive
  rw [hv.sum,hl] at this
  contradiction

theorem partition_base (d : ℕ) :
    (indexPartitions 0 d).card = if d = 0 then 1 else 0 := by
  by_cases h : d = 0
  · subst d
    rfl
  rw [if_neg h,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro L hL
  obtain ⟨hv,hl⟩ := mem_indexPartitions.mp hL
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  exact h hv.sum.symm

theorem partition_step (c d : ℕ) :
    (indexPartitions (c+1) d).card = (indexPartitions c d).card +
      if c+1 ≤ d then (indexPartitions (c+1) (d-(c+1))).card else 0 := by
  have he : indexPartitions (c+1) d = indexPartitions c d ∪ fullLength (c+1) d := by
    ext L
    rw [Finset.mem_union,mem_indexPartitions,mem_indexPartitions,mem_fullLength,← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  have hd : Disjoint (indexPartitions c d) (fullLength (c+1) d) := by
    apply Finset.disjoint_left.mpr
    intro L h g
    have := (mem_indexPartitions.mp h).2
    have := (mem_fullLength.mp g).2
    omega
  rw [he,Finset.card_union_of_disjoint hd,fullLength_card]

end FiniteHilbert.Segre.Kronecker
