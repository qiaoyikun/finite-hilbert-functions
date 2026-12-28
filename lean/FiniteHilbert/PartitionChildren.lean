import FiniteHilbert.MovePartitionParts

/-! List all lower covers in the dominance lattice without comparing all partitions. -/
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {m n r p q : ℕ} {l k : List ℕ} {P Q : Nat.Partition n}

def children (l : List ℕ) : List (List ℕ) :=
  (l.flatMap fun p ↦ (0 :: l).filterMap fun q ↦
    if q+2 ≤ p ∧ (p = q+2 ∨ l.all fun i ↦ decide (¬ (q < i ∧ i < p))) then
      some (moveName l q p) else none).dedup

theorem children_nodup (l : List ℕ) : (children l).Nodup := List.nodup_dedup _

theorem mem_children : k ∈ children (descending P) ↔
    ∃ Q : Nat.Partition n, partitionEdge P Q ∧ k = descending Q := by
  have step (b : Prop) [Decidable b] (v : List ℕ) :
      (if b then some v else none) = some k ↔ b ∧ v = k := by split <;> simp_all
  simp only [children,List.mem_dedup,List.mem_flatMap,List.mem_filterMap,
    List.mem_cons,List.all_eq_true,decide_eq_true_eq,descending_mem,step]
  constructor
  · rintro ⟨p,hp,q,hq,⟨hg,hn⟩,rfl⟩
    have ht : Transfer P q p := ⟨hg,hp,hq,hn.imp_right fun h i hi hj hi' ↦ h i hi' ⟨hi,hj⟩⟩
    obtain ⟨Q,hQ⟩ := ht.realize
    exact ⟨Q,(transfer_iff ..).mpr ⟨q,p,ht,hQ⟩,hQ.name⟩
  rintro ⟨Q,h,rfl⟩
  obtain ⟨q,p,ht,hm⟩ := (transfer_iff ..).mp h
  exact ⟨p,ht.upper,q,ht.lower,⟨ht.gap,
    ht.next.imp_right fun e i hi h' ↦ e i h'.1 h'.2 hi⟩,hm.name⟩

theorem child_iff : descending Q ∈ children (descending P) ↔ partitionEdge P Q := by
  rw [mem_children]
  exact ⟨fun ⟨R,h,e⟩ ↦ (descending_injective n e).symm ▸ h,fun h ↦ ⟨Q,h,rfl⟩⟩

end FiniteHilbert.Segre.Collision
