import FiniteHilbert.PartitionRowSum
import FiniteHilbert.DescendingPartitions
import FiniteHilbert.ColumnPartition

/-! Positive weights make the row sum a noncolumn partition. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem descending_coe (P : Nat.Partition m) :
    (↑(descending P) : Multiset ℕ) = P.parts := Multiset.sort_eq _ _

theorem descending_pos (P : Nat.Partition m) : ∀ i ∈ descending P, 0 < i := by
  intro i hi
  exact P.parts_pos (by rw [← descending_coe P]; exact Multiset.mem_coe.mpr hi)

theorem descending_sum (P : Nat.Partition m) : (descending P).sum = m := by
  rw [← Multiset.sum_coe,descending_coe,P.parts_sum]

def sumPartition (hs : m+r = n) (P : Nat.Partition m) (Q : Nat.Partition r) : Nat.Partition n :=
  ⟨addRows (descending P) (descending Q),
    fun hz ↦ addRows_pos (descending_pos P) (descending_pos Q) _ (Multiset.mem_coe.mp hz),
    by rw [Multiset.sum_coe,addRows_sum,descending_sum,descending_sum,hs]⟩

theorem descending_add (hs : m+r = n) (P : Nat.Partition m) (Q : Nat.Partition r) :
    descending (sumPartition hs P Q) = addRows (descending P) (descending Q) :=
  List.eq_of_perm_of_sorted (Multiset.coe_eq_coe.mp (descending_coe _))
    (Multiset.sort_sorted _ _) (addRows_sorted (Multiset.sort_sorted _ _) (Multiset.sort_sorted _ _))

theorem tail_add (hs : m+r = n) (P : Nat.Partition m) (Q : Nat.Partition r) :
    partTail (sumPartition hs P Q) = partTail P + partTail Q := by
  funext c
  simp only [partTail,descending_add,addRows_drop,addRows_sum,Pi.add_apply]

theorem descending_cons (hm : 0 < m) (P : Nat.Partition m) :
    ∃ i l, descending P = i :: l ∧ 0 < i := by
  cases h : descending P with
  | nil =>
    have he := descending_sum P
    simp [h] at he
    omega
  | cons i l => exact ⟨i,l,rfl,descending_pos P _ (by simp [h])⟩

theorem sum_noncolumn (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) : sumPartition hs P Q ≠ columnPartition n := by
  obtain ⟨i,l,hi,hi'⟩ := descending_cons hm P
  obtain ⟨j,k,hj,hj'⟩ := descending_cons hr Q
  intro he
  have h : i+j ∈ (sumPartition hs P Q).parts := by
    rw [← descending_coe,descending_add,hi,hj,addRows]
    simp
  rw [he] at h
  have := (Multiset.mem_replicate.mp h).2
  omega

end FiniteHilbert.Segre.Collision
