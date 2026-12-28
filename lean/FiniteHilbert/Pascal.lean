import HilbertModality.CountBounds

/-!
# Computing nontrivial occurrences in Pascal's triangle

Scan the smaller index up to log₂ l and use binary search in the
larger index. Inserting both orders in a finite set counts a diagonal
occurrence exactly once.
-/

open HilbertModality.Counts Finset
namespace FiniteHilbert.Pascal

/-- Compute (k+j choose j) by j exact divisions. -/
def value (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => ((k+j+1) * value k j) / (j+1)

theorem value_eq (k j : ℕ) : value k j = pascal k j := by
  induction j with
  | zero => simp [value,pascal]
  | succ j ih =>
    rw [value,ih,pascal,pascal,← add_assoc k j 1]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos j) (Nat.succ_mul_choose_eq (k+j) j)

/-- Search the closed interval of possible larger indices. -/
def search (l j lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := (lo+hi)/2
    if value mid j < l then search l j (mid+1) hi else search l j lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem search_eq {l j k lo hi : ℕ} (hj : 1 ≤ j) (hk : pascal k j = l)
    (hl : lo ≤ k) (hu : k ≤ hi) : search l j lo hi = k := by
  rw [search]
  split
  · dsimp only
    split
    · rename_i h
      rw [value_eq,← hk] at h
      have ht := (pascal_left hj).lt_iff_lt.mp h
      exact search_eq hj hk ht hu
    rename_i h
    rw [value_eq,← hk,not_lt] at h
    exact search_eq hj hk hl ((pascal_left hj).le_iff_le.mp h)
  omega
termination_by hi-lo
decreasing_by all_goals omega

def entries (l : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 2 (Nat.log 2 l)).biUnion fun j ↦
    let k := search l j j l
    if j ≤ k ∧ value k j = l then {(j,k),(k,j)} else ∅

private theorem both {l j k : ℕ} (hj : 2 ≤ j) (hle : j ≤ k) (he : pascal k j = l) :
    (j,k) ∈ entries l ∧ (k,j) ∈ entries l := by
  have hr := search_eq (by omega : 1 ≤ j) he hle
    (show k ≤ l by have := pascal_bound k (by omega : 1 ≤ j); omega)
  constructor <;> apply mem_biUnion.mpr <;>
    refine ⟨j,mem_Icc.mpr ⟨hj,pascal_log hle he⟩,?_⟩ <;>
    simp [hr,value_eq,he,hle]

theorem entries_eq (l : ℕ) : (↑(entries l) : Set (ℕ × ℕ)) = pairs l := by
  ext ⟨n,e⟩
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    obtain ⟨hj,_⟩ := mem_Icc.mp hj
    dsimp only at h
    split at h
    · rename_i ht
      rw [value_eq] at ht
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hj,hj.trans ht.1,(pascal_symm _ _).trans ht.2⟩
      exact ⟨hj.trans ht.1,hj,ht.2⟩
    simp at h
  rintro ⟨hn,he,h⟩
  rcases le_total n e with hne|hen
  · exact (both hn hne ((pascal_symm _ _).trans h)).1
  exact (both he hen h).2

theorem entries_card (l : ℕ) : (entries l).card = ordered l := by
  rw [← Set.ncard_coe_Finset,entries_eq,ordered]

end FiniteHilbert.Pascal
