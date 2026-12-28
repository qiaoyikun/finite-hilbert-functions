import FiniteHilbert.ExactCalculator

/-!
# Maximum number of support points with an exact list of targets

The convention for an empty set of compatible partitions is zero.
The query about sources therefore only uses the maximum from three up.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}

def lengths (d : ℕ) (r : List ℕ) :=
  ((partitions d).filter fun l ↦ sameSet (rows d l) r).map List.length

def best (d : ℕ) (r : List ℕ) := (lengths d r).foldr max 0

theorem foldr_max (s : List ℕ) (hn : 0 < n) :
    n ≤ s.foldr max 0 ↔ ∃ m ∈ s, n ≤ m := by
  induction s with
  | nil => simp [hn.ne']
  | cons a s ih => simp [le_max_iff,ih]

theorem best_iff (hn : 0 < n) : n ≤ best d r ↔ Fits d r.toFinset n := by
  rw [best,foldr_max _ hn]
  simp only [lengths,List.mem_map,List.mem_filter,sameSet_iff,rows_eq,mem_partitions]
  constructor
  · rintro ⟨_,⟨l,⟨hl,hf⟩,rfl⟩,hm⟩
    exact ⟨l,hl,hm,hf⟩
  rintro ⟨l,hp,hm,hf⟩
  exact ⟨_,⟨l,⟨hp,hf⟩,rfl⟩,hm⟩

theorem code_best (d : ℕ) (r : List ℕ) :
    code d r = if 4 ≤ best d r then 2 else if 3 ≤ best d r then 1 else 0 := by
  simp only [code,test_iff,best_iff (show 0 < 4 by decide),best_iff (show 0 < 3 by decide)]

end FiniteHilbert.BinaryForms.Exact
