import FiniteHilbert.PartitionCoordinates
import FiniteHilbert.ExceptionTotals

/-! Read the partitions directly from a representative with the prescribed totals. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem partition_single (hv : valid L) (he : ∀ t, total L t = if a = t then n else 0) :
    ∃ S : Nat.Partition n, L.Perm (atLabel a S) := by
  let S := partitionAt hv (show total L a = n by simp [he])
  have hp : L.Perm (atLabel a S) := by
    apply parts_iff.mpr
    intro t
    rw [label_parts]
    split
    · subst t; rfl
    exact parts_zero hv ((he t).trans (if_neg ‹¬ a = t›))
  exact ⟨S,hp⟩

theorem recover_one (hx : Represents L x) (he : ∀ t, total L t = if a = t then n else 0) :
    ∃ S : NonColumn n, x = oneNode S := by
  obtain ⟨S,hp⟩ := partition_single hx.properties.1.1 he
  have hs := perm_rep hx hp
  let P : NonColumn n := ⟨S,(label_admissible a S).mp hs.properties.1⟩
  exact ⟨P,(one_eq P hs).symm⟩

theorem partition_pair (hs : m+r = n) (hv : valid L) (hne : a ≠ b)
    (he : total L = weights n m a b) :
    ∃ (P : Nat.Partition m) (Q : Nat.Partition r), L.Perm (atPair a b P Q) := by
  let P := partitionAt hv (show total L a = m by simp [he,weights,hne.symm])
  let Q := partitionAt hv (show total L b = r by simp [he,weights,hne,← hs])
  have hp : L.Perm (atPair a b P Q) := by
    apply parts_iff.mpr
    intro t
    rw [atPair,parts_add,label_parts,label_parts]
    by_cases ha : a = t
    · subst t; rw [if_pos rfl,if_neg hne.symm,add_zero]; rfl
    by_cases hb : b = t
    · subst t; rw [if_neg ha,if_pos rfl,zero_add]; rfl
    simp [ha,hb,parts_zero hv (show total L t = 0 by simp [he,weights,ha,hb])]
  exact ⟨P,Q,hp⟩

theorem recover_duo (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (hx : Represents L x) (hne : a ≠ b) (he : total L = weights n m a b) :
    ∃ P Q, x = duoNode hm hr hs P Q := by
  obtain ⟨P,Q,hp⟩ := partition_pair hs hx.properties.1.1 hne he
  exact ⟨P,Q,(duo_eq hm hr hs hne (perm_rep hx hp)).symm⟩

end FiniteHilbert.Segre.Collision
