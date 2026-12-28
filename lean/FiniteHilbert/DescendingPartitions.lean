import FiniteHilbert.PartitionBlocks
import FiniteHilbert.RankedBlocks

/-! A decreasing partition is a ranked record with one block in each row. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}

def descending (P : Nat.Partition m) := P.parts.sort (· ≥ ·)

def partTail (P : Nat.Partition m) (c : ℕ) := ((descending P).drop c).sum

def rowsAt (a : ℂ) (l : List ℕ) : List (Blocks ℂ) := l.map fun k ↦ [(a,k)]

theorem rows_flat (a : ℂ) (l : List ℕ) :
    (rowsAt a l).flatten = l.map (Prod.mk a) := by
  induction l <;> simp_all [rowsAt]

theorem rows_ranked {l : List ℕ} (a : ℂ) (hp : ∀ k ∈ l, 0 < k)
    (hs : l.Sorted (· ≥ ·)) : Ranked (rowsAt a l) := by
  induction l with
  | nil => exact .nil
  | cons k l ih =>
    rw [List.sorted_cons] at hs
    refine .cons (by simp) (by simp [hp k (by simp)]) (by simp [Thin]) ?_
      (ih (fun j hj ↦ hp _ (List.mem_cons_of_mem _ hj)) hs.2)
    intro z hz
    change z ∈ (rowsAt a l).flatten at hz
    rw [rows_flat] at hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    simpa using hs.1 _ hj

theorem descending_perm (a : ℂ) (P : Nat.Partition m) :
    (atLabel a P).Perm (rowsAt a (descending P)).flatten := by
  rw [rows_flat]
  exact (Multiset.coe_eq_coe.mp ((Multiset.coe_toList P.parts).trans
    (Multiset.sort_eq _ _).symm)).map (Prod.mk a)

theorem descending_ranked (a : ℂ) (P : Nat.Partition m) :
    Ranked (rowsAt a (descending P)) := by
  apply rows_ranked _ _ (Multiset.sort_sorted _ _)
  intro k hk
  exact P.parts_pos (by rw [← Multiset.sort_eq (· ≥ ·) P.parts]; exact Multiset.mem_coe.mpr hk)

theorem partTail_eq (a : ℂ) (P : Nat.Partition m) (c : ℕ) :
    total ((rowsAt a (descending P)).drop c).flatten a = partTail P c := by
  rw [show (rowsAt a (descending P)).drop c = rowsAt a ((descending P).drop c) by
    simp [rowsAt,List.map_drop],rows_flat]
  simp [total,partTail,Function.comp_def]

end FiniteHilbert.Segre.Collision
