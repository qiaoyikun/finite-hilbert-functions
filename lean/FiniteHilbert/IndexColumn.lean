import FiniteHilbert.IndexPartitions

/-! A bijection for exact-length partitions by adjoining a column of ones. -/
namespace FiniteHilbert.Segre.Kronecker

open BinaryForms.Exact
variable {L M : List ℕ} {c d : ℕ}

def fullLength (c d : ℕ) := (indexPartitions c d).filter fun L ↦ L.length = c

theorem mem_fullLength : L ∈ fullLength c d ↔ Parts d L ∧ L.length = c := by
  rw [fullLength,Finset.mem_filter,mem_indexPartitions]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

theorem pad_sorted (h : L ∈ indexPartitions c d) : (pad c L).Sorted (· ≤ ·) := by
  rw [pad,List.Sorted,List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (.inr le_rfl),(mem_indexPartitions.mp h).1.sorted,?_⟩
  intro a ha b _
  have := (List.mem_replicate.mp ha).2
  omega

def addColumn (c : ℕ) (L : List ℕ) := (pad c L).map Nat.succ

theorem succ_sum (L : List ℕ) : (L.map Nat.succ).sum = L.sum + L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,List.length_cons]; omega

theorem addColumn_mem (h : L ∈ indexPartitions c d) : addColumn c L ∈ fullLength c (d+c) := by
  have hs := pad_sorted h
  rw [mem_fullLength,addColumn,List.length_map,pad_length h]
  refine ⟨⟨?_,List.Pairwise.map Nat.succ (fun _ _ ↦ Nat.succ_le_succ) hs,?_⟩,rfl⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.succ_pos j
  rw [succ_sum,pad_sum h,pad_length h]

theorem removeColumn (h : L ∈ fullLength c (d+c)) :
    ∃ M ∈ indexPartitions c d, addColumn c M = L := by
  obtain ⟨hv,hl⟩ := mem_fullLength.mp h
  let P := L.map Nat.pred
  have hp : P.map Nat.succ = L := by
    rw [show P = L.map Nat.pred from rfl,List.map_map]
    exact List.map_congr_left (fun i hi ↦ Nat.succ_pred_eq_of_pos (hv.positive i hi))
      |>.trans (List.map_id _)
  have hl' : P.length = c := (List.length_map ..).trans hl
  have hs : P.sum = d := by
    have := succ_sum P
    rw [hp,hv.sum,hl'] at this
    omega
  have he := exists_pad P
  rw [hl',hs] at he
  obtain ⟨M,hm,hu⟩ := he
  refine ⟨M,hm,List.eq_of_perm_of_sorted ?_ (mem_fullLength.mp (addColumn_mem hm)).1.sorted hv.sorted⟩
  exact (hu.symm.map Nat.succ).trans (hp ▸ List.Perm.refl _)

end FiniteHilbert.Segre.Kronecker
