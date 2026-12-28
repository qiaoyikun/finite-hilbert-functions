import FiniteHilbert.Pascal
import HilbertModality.CountFinite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# The one-vertex inverse problem

The nontrivial Pascal search is shared with the length calculator.
The two endpoint pairs agree at length two. Sorting after taking the
union removes this coincidence before producing any coefficient list.
-/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Inverse

def positive (l : ℕ) : Finset Pair :=
  Pascal.entries l ∪ if 2 ≤ l then {(1,l-1),(l-1,1)} else ∅

theorem positive_eq (l : ℕ) :
    (↑(positive l) : Set Pair) = atLength fullDomain weight l := by
  ext ⟨n,e⟩
  rw [positive, Finset.coe_union, Pascal.entries_eq]
  simp only [pairs,Set.mem_union,Set.mem_setOf_eq,atLength,fullDomain,weight,
    Finset.mem_coe]
  split <;> simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
    Finset.notMem_empty, or_false]
  all_goals
    by_cases hn : n = 1
    · rw [hn,one_pascal]
      omega
    by_cases he : e = 1
    · rw [he,pascal_one]
      omega
    omega

def fullPairs (l : ℕ) : List Pair :=
  (((positive l).image toLex).sort (· ≤ ·)).map ofLex

theorem fullPairs_nodup (l : ℕ) : (fullPairs l).Nodup :=
  (Finset.sort_nodup _ _).map ofLex.injective

theorem mem_fullPairs (l n e : ℕ) :
    (n,e) ∈ fullPairs l ↔ 1 ≤ n ∧ 1 ≤ e ∧ pascal n e = l := by
  have hm : (n,e) ∈ positive l ↔ 1 ≤ n ∧ 1 ≤ e ∧ pascal n e = l := by
    rw [← Finset.mem_coe,positive_eq]
    exact and_assoc
  rw [← hm]
  simp [fullPairs]

theorem fullPairs_length (l : ℕ) :
    (fullPairs l).length = ordered l + trivialCount l := by
  rw [fullPairs, List.length_map, Finset.length_sort,
    Finset.card_image_of_injective _ toLex.injective,
    ← Set.ncard_coe_Finset, positive_eq]
  exact (full_size l).card

theorem fullPairs_distinct (l : ℕ) :
    ((fullPairs l).map fun p ↦ fullSequence p.1 p.2).Nodup := by
  apply (fullPairs_nodup l).map_on
  rintro ⟨n,e⟩ h ⟨m,r⟩ k eq
  obtain ⟨_,he,_⟩ := (mem_fullPairs _ _ _).mp h
  obtain ⟨_,hr,_⟩ := (mem_fullPairs _ _ _).mp k
  change fullSequence n e = fullSequence m r at eq
  have ee := congrArg List.length eq
  simp [fullSequence] at ee
  subst r
  cases e
  · omega
  rw [full_start,full_start] at eq
  exact Prod.ext (List.cons.inj (List.cons.inj eq).2).1 rfl

end FiniteHilbert.Inverse
