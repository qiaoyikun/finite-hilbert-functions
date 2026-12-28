import FiniteHilbert.WeightPartitions

/-! Enumerate singular multisets by padding ordinary partitions with zeros. -/
namespace FiniteHilbert.Segre.Kronecker

open BinaryForms.Exact
variable {L M : List ℕ} {c d : ℕ}

def indexPartitions (c d : ℕ) : Finset (List ℕ) :=
  (partitions d).toFinset.filter (fun L ↦ L.length ≤ c)

theorem mem_indexPartitions : L ∈ indexPartitions c d ↔ Parts d L ∧ L.length ≤ c := by
  rw [indexPartitions,Finset.mem_filter,List.mem_toFinset,mem_partitions]

def pad (c : ℕ) (L : List ℕ) := List.replicate (c-L.length) 0 ++ L

theorem pad_length (h : L ∈ indexPartitions c d) : (pad c L).length = c := by
  have := (mem_indexPartitions.mp h).2
  rw [pad,List.length_append,List.length_replicate]
  omega

theorem pad_sum (h : L ∈ indexPartitions c d) : (pad c L).sum = d := by
  simp [pad,List.sum_replicate,(mem_indexPartitions.mp h).1.sum]

theorem pad_count (h : L ∈ indexPartitions c d) : (pad c L).count 0 = c-L.length := by
  have hn : 0 ∉ L := fun hm ↦ (Nat.lt_irrefl _) ((mem_indexPartitions.mp h).1.positive 0 hm)
  simp [pad,List.count_replicate,List.count_eq_zero.mpr hn]

theorem unpad (h : L ∈ indexPartitions c d) :
    (pad c L).filter (· != 0) = L := by
  have he : L.filter (· != 0) = L :=
    List.filter_eq_self.mpr fun k hk ↦ bne_iff_ne.mpr
      (show 0 < k from (mem_indexPartitions.mp h).1.positive k hk).ne'
  simp [pad,List.filter_replicate,he]

theorem pad_unique (h : L ∈ indexPartitions c d) (g : M ∈ indexPartitions c d)
    (hp : (pad c L).Perm (pad c M)) : L = M := by
  have he := hp.filter (· != 0)
  rw [unpad h,unpad g] at he
  exact List.eq_of_perm_of_sorted he (mem_indexPartitions.mp h).1.sorted
    (mem_indexPartitions.mp g).1.sorted

theorem exists_pad (L : List ℕ) :
    ∃ M ∈ indexPartitions L.length L.sum, L.Perm (pad L.length M) := by
  let Z := L.filter (· == 0)
  let J := L.filter (fun i ↦ !(i == 0))
  have hp : (Z ++ J).Perm L := List.filter_append_perm _ _
  have hz : Z = List.replicate Z.length 0 := List.eq_replicate_of_mem
    (fun _ hk ↦ beq_iff_eq.mp (List.mem_filter.mp hk).2)
  let M := (↑J : Multiset ℕ).sort (· ≤ ·)
  have he : M.Perm J := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  have hs : (Z ++ M).Perm L := (he.append_left Z).trans hp
  have hl := hs.length_eq
  rw [List.length_append] at hl
  have hv : Parts L.sum M := by
    refine ⟨fun k hk ↦ ?_,Multiset.sort_sorted _ _,?_⟩
    · have h0 := (List.mem_filter.mp (show k ∈ J from he.mem_iff.mp hk)).2
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at h0
      omega
    have hd := hs.sum_eq
    rw [List.sum_append,show Z.sum = 0 from by rw [hz]; simp [List.sum_replicate],zero_add] at hd
    exact hd
  refine ⟨M,mem_indexPartitions.mpr ⟨hv,by omega⟩,?_⟩
  rw [pad,show L.length - M.length = Z.length by omega,← hz]
  exact hs.symm

end FiniteHilbert.Segre.Kronecker
