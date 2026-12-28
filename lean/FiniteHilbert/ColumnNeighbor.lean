import FiniteHilbert.PartitionOrder

/-! The column and its unique upper neighbour in the dominance order. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}
open scoped PartitionOrder

def nearColumn (hn : 2 ≤ n) : Nat.Partition n where
  parts := 2 ::ₘ Multiset.replicate (n-2) 1
  parts_pos := by
    intro k hk
    simp only [Multiset.mem_cons,Multiset.mem_replicate] at hk
    omega
  parts_sum := by simp; omega

theorem partProfile_le (P : Nat.Partition n) (j : ℕ) : partProfile P j ≤ n := by
  rw [← atProfile 0 P]
  exact (profile_le _ _ _).trans (by simp [label_total])

theorem partProfile_first (P : Nat.Partition n) : partProfile P 1 = P.parts.card := by
  rw [← atProfile 0 P,parts_card (label_valid _ _),label_parts,if_pos rfl]

theorem partProfile_zero (P : Nat.Partition n) : partProfile P 0 = 0 := by
  rw [← atProfile 0 P,profile_zero]

theorem column_le (P : Nat.Partition n) : columnPartition n ≤ P := by
  rw [partition_profile]
  intro j
  cases j with
  | zero => simp [partProfile_zero]
  | succ j => simpa [partProfile,columnPartition] using partProfile_le P (j+1)

theorem near_profile (hn : 2 ≤ n) (j : ℕ) : partProfile (nearColumn hn) (j+2) = n := by
  simp [partProfile,nearColumn,min_eq_right (show 2 ≤ j+2 by omega),
    min_eq_right (show 1 ≤ j+2 by omega)]
  omega

theorem near_ne (hn : 2 ≤ n) : nearColumn hn ≠ columnPartition n := by
  rw [← card_parts_lt]
  simp [nearColumn]
  omega

theorem near_le (h : P ≠ columnPartition m) (hm : 2 ≤ m) :
    nearColumn hm ≤ P := by
  rw [partition_profile]
  intro j
  match j with
  | 0 => simp [partProfile_zero]
  | 1 =>
    rw [partProfile_first,partProfile_first]
    have hp := (card_parts_lt _).mpr h
    simp [nearColumn]
    omega
  | j+2 =>
    rw [near_profile]
    exact partProfile_le _ _

theorem column_edge (hn : 2 ≤ n) (P : Nat.Partition n) :
    columnPartition n ⋖ P ↔ P = nearColumn hn := by
  have ht : columnPartition n < nearColumn hn :=
    lt_of_le_of_ne (column_le _) (near_ne hn).symm
  constructor
  · intro h
    exact ((near_le h.ne.symm hn).eq_or_lt.resolve_right (h.2 ht)).symm
  rintro rfl
  exact ⟨ht,fun R h₁ h₂ ↦ h₂.not_ge (near_le h₁.ne.symm hn)⟩

end FiniteHilbert.Segre.Collision
