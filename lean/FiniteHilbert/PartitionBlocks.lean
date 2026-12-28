import FiniteHilbert.RootPartitions
import FiniteHilbert.TrackedRoots

/-! Attach every part of a partition to a single label. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

def atLabel (a : ℂ) (P : Nat.Partition m) : Blocks ℂ := P.parts.toList.map (Prod.mk a)

theorem parts_zero (hv : valid L) (h : total L t = 0) : parts L t = 0 := by
  rw [← parts_sum,Multiset.sum_eq_zero_iff] at h
  exact Multiset.eq_zero_of_forall_notMem fun k hk ↦ (parts_pos hv hk).ne' (h k hk)

theorem label_valid (a : ℂ) (P : Nat.Partition m) : valid (atLabel a P) := by
  intro z hz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
  exact P.parts_pos (Multiset.mem_toList.mp hk)

theorem label_size (a : ℂ) (P : Nat.Partition m) : size (atLabel a P) = m := by
  simpa [size,atLabel,Function.comp_def] using P.parts_sum

theorem label_parts (a : ℂ) (P : Nat.Partition m) (t : ℂ) :
    parts (atLabel a P) t = if a = t then P.parts else 0 := by
  unfold atLabel
  conv_rhs => rw [← Multiset.coe_toList P.parts]
  generalize P.parts.toList = l
  induction l with
  | nil => simp [parts]
  | cons k l ih =>
    by_cases h : a = t
    · subst t; simp [parts,ih]
    simp [parts,ih,h]

theorem label_total (a : ℂ) (P : Nat.Partition m) (t : ℂ) :
    total (atLabel a P) t = if a = t then m else 0 := by
  rw [← parts_sum,label_parts]
  split <;> simp [P.parts_sum]

theorem relabel_at (a : ℂ) (P : Nat.Partition m) (f : ℂ → ℂ) :
    relabel (atLabel a P) f = atLabel (f a) P := by
  simp [relabel,atLabel,Function.comp_def]

end FiniteHilbert.Segre.Collision
