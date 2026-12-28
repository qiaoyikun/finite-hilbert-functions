import FiniteHilbert.PartitionLayerCounts
import FiniteHilbert.WeightPartitions

/-! Reuse the binary-form partition enumerator to evaluate the partition numbers. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

open BinaryForms.Exact

def listPartition {l : List ℕ} (h : Parts n l) : Nat.Partition n :=
  ⟨l,fun hk ↦ h.positive _ (Multiset.mem_coe.mp hk),by rw [Multiset.sum_coe,h.sum]⟩

theorem listPartition_inj {l k : List ℕ} (hl : Parts n l) (hk : Parts n k)
    (h : listPartition hl = listPartition hk) : l = k :=
  List.eq_of_perm_of_sorted
    (Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts h)) hl.sorted hk.sorted

def listed (n : ℕ) := (partitions n).toFinset

def listedEquiv (n : ℕ) : ↥(listed n) ≃ Nat.Partition n :=
  Equiv.ofBijective
    (fun l ↦ listPartition (mem_partitions.mp (List.mem_toFinset.mp l.property))) (by
      constructor
      · intro l k he
        exact Subtype.ext (listPartition_inj _ _ he)
      intro P
      let l := P.parts.sort (· ≤ ·)
      have he : (↑l : Multiset ℕ) = P.parts := Multiset.sort_eq _ _
      have hl : Parts n l :=
        ⟨fun _ hk ↦ P.parts_pos (he ▸ Multiset.mem_coe.mpr hk),Multiset.sort_sorted _ _,
          by rw [← Multiset.sum_coe,he,P.parts_sum]⟩
      exact ⟨⟨l,List.mem_toFinset.mpr (mem_partitions.mpr hl)⟩,Nat.Partition.ext he⟩)

theorem partCount_eq (n : ℕ) : partCount n = (listed n).card :=
  (Fintype.card_congr (listedEquiv n).symm).trans (Fintype.card_coe _)

end FiniteHilbert.Segre.Collision
