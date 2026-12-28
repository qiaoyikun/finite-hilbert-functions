import FiniteHilbert.PartitionBlocks

/-! Among one-root records only the column partition is excluded. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

def columnPartition (n : ℕ) : Nat.Partition n :=
  ⟨Multiset.replicate n 1,fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; decide,by simp⟩

theorem card_parts_lt (P : Nat.Partition m) :
    P.parts.card < m ↔ P ≠ columnPartition m := by
  constructor
  · rintro h rfl
    simp [columnPartition] at h
  intro h
  have hl : ∃ k ∈ P.parts, 1 < k := by
    by_contra! hc
    have he := (Multiset.eq_replicate_card (s := P.parts) (a := 1)).mpr
      fun k hk ↦ le_antisymm (hc _ hk) (P.parts_pos hk)
    have hs := P.parts_sum
    rw [he] at hs
    simp at hs
    exact h (Nat.Partition.ext (he.trans (by rw [hs]; rfl)))
  have hsum := Multiset.sum_lt_sum (f := Function.const ℕ 1) (g := fun i ↦ i)
    (s := P.parts) (fun i hi ↦ P.parts_pos hi) hl
  rw [Multiset.map_const,Multiset.map_id',P.parts_sum] at hsum
  simpa using hsum

theorem parts_card (hv : valid L) (t : ℂ) : profile L t 1 = (parts L t).card := by
  induction L with
  | nil => simp [parts]
  | cons z L ih =>
    obtain ⟨a,k⟩ := z
    rw [valid_cons] at hv
    by_cases h : a = t
    · subst a
      simp [parts,min_eq_left (show 1 ≤ k from hv.1),ih hv.2,add_comm]
    simp [parts,h,ih hv.2]

theorem label_admissible (a : ℂ) (P : Nat.Partition m) :
    Admissible (atLabel a P) ↔ P ≠ columnPartition m := by
  rw [Admissible,and_iff_right (label_valid _ _),← card_parts_lt]
  simp only [parts_card (label_valid _ _),label_size,label_parts]
  constructor
  · intro h; simpa using h a
  intro h t
  split
  · exact h
  simpa using (Nat.zero_le _).trans_lt h

end FiniteHilbert.Segre.Collision
