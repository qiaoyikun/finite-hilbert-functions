import FiniteHilbert.CountPartitionLists
import FiniteHilbert.AddPartitions

/-! Use decreasing lists as unambiguous names for the partition vertices. -/
namespace FiniteHilbert.Segre.Collision

open BinaryForms.Exact
variable {m n r p q : ℕ} {l k : List ℕ} {P Q : Nat.Partition n}

theorem descending_injective (n : ℕ) : Function.Injective (descending (m := n)) :=
  fun P Q h ↦ Nat.Partition.ext ((descending_coe P).symm.trans
    ((congrArg (fun l : List ℕ ↦ (↑l : Multiset ℕ)) h).trans (descending_coe Q)))

theorem size_of_name {P : Nat.Partition n} {Q : Nat.Partition m}
    (h : descending P = descending Q) : n = m :=
  (descending_sum P).symm.trans ((congrArg List.sum h).trans (descending_sum Q))

theorem descending_mem (P : Nat.Partition n) (p : ℕ) :
    p ∈ descending P ↔ p ∈ P.parts := by
  rw [← Multiset.mem_coe,descending_coe]

theorem descending_length (P : Nat.Partition n) : (descending P).length = P.parts.card := by
  rw [← Multiset.coe_card,descending_coe]

def names (n : ℕ) := (partitions n).map List.reverse

theorem mem_names : l ∈ names n ↔ ∃ P : Nat.Partition n, l = descending P := by
  rw [names,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have h := mem_partitions.mp hk
    let P := listPartition h
    refine ⟨P,List.eq_of_perm_of_sorted (Multiset.coe_eq_coe.mp ?_)
      (r := (· ≥ ·)) (List.pairwise_reverse.mpr h.sorted) (Multiset.sort_sorted _ _)⟩
    rw [Multiset.coe_reverse,descending_coe]
    rfl
  rintro ⟨P,rfl⟩
  refine ⟨(descending P).reverse,mem_partitions.mpr ⟨?_,?_,?_⟩,List.reverse_reverse _⟩
  · exact fun i hi ↦ descending_pos _ i (List.mem_reverse.mp hi)
  · exact List.pairwise_reverse.mpr (Multiset.sort_sorted _ _)
  rw [List.sum_reverse,descending_sum]

theorem enumerate_nodup (f a n : ℕ) : (enumerate f a n).Nodup := by
  induction f generalizing a n with
  | zero => cases n <;> simp [enumerate]
  | succ f ih =>
    rw [enumerate]
    split
    · simp
    refine List.nodup_flatMap.mpr ⟨fun t _ ↦ (ih t _).map List.cons_injective,
      (List.nodup_range' 1).pairwise_of_forall_ne ?_⟩
    intro t _ u _ h
    refine List.disjoint_iff_ne.mpr ?_
    intro l hl k hk
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hk
    exact fun he ↦ h (List.cons.inj he).1

theorem names_nodup (n : ℕ) : (names n).Nodup :=
  (enumerate_nodup n 1 n).map List.reverse_injective

end FiniteHilbert.Segre.Collision
