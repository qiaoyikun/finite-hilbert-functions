import FiniteHilbert.PartitionNames
import FiniteHilbert.TransferPartitionTarget

/-! Compute the destination of a move by deleting and reinserting parts. -/
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {m n r p q : ℕ} {l k : List ℕ} {P Q : Nat.Partition n}

theorem MovesTo.change_parts (h : MovesTo P Q q p) :
    Q.parts = (p-1) ::ₘ (q+1) ::ₘ ((P.parts.erase p).erase q) := by
  obtain ⟨R,hP,hQ⟩ := Move.lists h (label_valid _ _) (label_valid _ _)
  have hp := parts_iff.mp hP 0
  have hq := parts_iff.mp hQ 0
  have hg : q+2 ≤ p := Move.gap h
  have he : p ≠ 0 := by omega
  have he' : p-1 ≠ 0 := by omega
  simp [label_parts,withPair,singleBlock,parts,he,he'] at hp hq
  by_cases ez : q = 0
  · subst q
    have hz : 0 ∉ P.parts.erase p :=
      fun hz ↦ (P.parts_pos (Multiset.mem_of_mem_erase hz)).ne' rfl
    simp only [↓reduceIte,List.append_nil,parts] at hp
    rw [Multiset.erase_of_notMem hz,hp]
    simpa using hq
  simp [ez,parts] at hp
  simpa [hp] using hq

def moveName (l : List ℕ) (q p : ℕ) : List ℕ :=
  List.orderedInsert (· ≥ ·) (p-1) (List.orderedInsert (· ≥ ·) (q+1) ((l.erase p).erase q))

theorem MovesTo.name (h : MovesTo P Q q p) :
    moveName (descending P) q p = descending Q := by
  have hs : List.Sorted (· ≥ ·) (((descending P).erase p).erase q) :=
    List.Pairwise.sublist (List.erase_sublist.trans List.erase_sublist) (Multiset.sort_sorted _ _)
  apply List.eq_of_perm_of_sorted (r := (· ≥ ·)) _
    (List.Sorted.orderedInsert _ _ (List.Sorted.orderedInsert _ _ hs)) (Multiset.sort_sorted _ _)
  refine (List.perm_orderedInsert ..).trans
    (((List.perm_orderedInsert ..).cons _).trans (Multiset.coe_eq_coe.mp ?_))
  change (p-1) ::ₘ (q+1) ::ₘ (↑(((descending P).erase p).erase q) : Multiset ℕ) =
    ↑(descending Q)
  rw [← Multiset.coe_erase,← Multiset.coe_erase,descending_coe,descending_coe,h.change_parts]

end FiniteHilbert.Segre.Collision
