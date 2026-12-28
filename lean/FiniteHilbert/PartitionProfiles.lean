import FiniteHilbert.DescendingPartitions
import FiniteHilbert.LocalProfileCuts

/-! Column sums and remaining lengths give the same comparison of partitions. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}

def partProfile (P : Nat.Partition m) (j : ℕ) := (P.parts.map (min j)).sum

theorem label_profile (a : ℂ) (P : Nat.Partition m) (t : ℂ) (j : ℕ) :
    profile (atLabel a P) t j = if a = t then partProfile P j else 0 := by
  by_cases h : a = t
  · subst t
    simp [profile,atLabel,Function.comp_def,partProfile]
    rw [← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList]
  simp [profile,atLabel,Function.comp_def,h]

theorem descending_profile (a : ℂ) (P : Nat.Partition m) :
    profile (rowsAt a (descending P)).flatten a = partProfile P := by
  funext j
  rw [← show profile (atLabel a P) a j = profile (rowsAt a (descending P)).flatten a j from
      ((descending_perm a P).map _).sum_eq,
    label_profile,if_pos rfl]

theorem partProfile_iff (P : Nat.Partition m) (Q : Nat.Partition r) :
    partProfile P ≤ partProfile Q ↔ partTail P ≤ partTail Q := by
  rw [← descending_profile 0 P,← descending_profile 0 Q,
    (descending_ranked 0 P).local_iff (descending_ranked 0 Q)]
  simp only [partTail_eq,Pi.le_def]

theorem Ranked.local_part (hr : Ranked rows) (he : profile rows.flatten a = partProfile P)
    (c : ℕ) : total (rows.drop c).flatten a = partTail P c :=
  (hr.local_eq (descending_ranked a P) (he.trans (descending_profile a P).symm) c).trans
    (partTail_eq a P c)

end FiniteHilbert.Segre.Collision
