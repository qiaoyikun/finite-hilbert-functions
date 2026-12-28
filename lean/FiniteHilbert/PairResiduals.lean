import FiniteHilbert.PartitionProfiles
import FiniteHilbert.PartitionNodes
import FiniteHilbert.SingleRootTarget

/-! The cut statistic for a pair is the sum of the two partition tails. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}

theorem perm_roots (h : L.Perm M) : rootsOf L = rootsOf M := by
  ext t
  simp only [rootsOf,List.mem_toFinset,(h.map Prod.fst).mem_iff]

theorem perm_profile (h : L.Perm M) (a : ℂ) : profile L a = profile M a :=
  funext fun _ ↦ (h.map _).sum_eq

theorem atProfile (a : ℂ) (P : Nat.Partition m) : profile (atLabel a P) a = partProfile P := by
  funext j; rw [label_profile,if_pos rfl]

theorem duo_first (P : Nat.Partition m) (Q : Nat.Partition r) :
    profile (atPair 0 1 P Q) 0 = partProfile P := by
  funext j; simp [atPair,profile_append,label_profile]

theorem duo_second (P : Nat.Partition m) (Q : Nat.Partition r) :
    profile (atPair 0 1 P Q) 1 = partProfile Q := by
  funext j; simp [atPair,profile_append,label_profile]

theorem Ranked.one_tail (hr : Ranked rows) (hm : 0 < m)
    (he : (atLabel a P).Perm rows.flatten) : tails rows = partTail P := by
  funext c
  rw [← hr.single_length ((perm_roots he).symm.trans (label_roots hm a P)) c]
  exact hr.local_part ((perm_profile he a).symm.trans (atProfile a P)) c

theorem Ranked.duo_tail (hr : Ranked rows) (hm : 0 < m) (hq : 0 < r)
    (he : (atPair 0 1 P Q).Perm rows.flatten) : tails rows = partTail P + partTail Q := by
  funext c
  have h := support_drop he c
  rw [duo_roots hm hq] at h
  have hs := (sum_total_iff (hr.drop c).valid_flat _).mpr h
  rw [Finset.sum_pair zero_ne_one,
    hr.local_part ((perm_profile he 0).symm.trans (duo_first P Q)),
    hr.local_part ((perm_profile he 1).symm.trans (duo_second P Q))] at hs
  exact hs.symm

end FiniteHilbert.Segre.Collision
