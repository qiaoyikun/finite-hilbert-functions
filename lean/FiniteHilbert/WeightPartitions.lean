import FiniteHilbert.RootWeightsList

/-!
# Enumerating weakly increasing lists of positive multiplicities

Selecting the smallest unused part first keeps the search at the
scale of integer partitions. The degree bounds the recursion depth.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}

def enumerate : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, d => if d = 0 then [[]] else []
  | f+1, a, d =>
    if d = 0 then [[]] else
      (List.range' a (d+1-a)).flatMap fun t ↦
        (enumerate f t (d-t)).map (List.cons t)

private theorem empty_parts {a f : ℕ} (ha : 1 ≤ a) :
    l ∈ enumerate f a 0 ↔
      (∀ t ∈ l, a ≤ t) ∧ l.Sorted (· ≤ ·) ∧ l.sum = 0 := by
  have he : enumerate f a 0 = [[]] := by cases f <;> rfl
  rw [he,List.mem_singleton]
  cases l with
  | nil => simp [List.Sorted]
  | cons t l =>
    refine iff_of_false (by simp) fun h ↦ ?_
    have ht := h.1 t (by simp)
    have hs := h.2.2
    rw [List.sum_cons] at hs
    omega

theorem mem_enumerate {a f : ℕ} (ha : 1 ≤ a) (hd : d ≤ f) :
    l ∈ enumerate f a d ↔
      (∀ t ∈ l, a ≤ t) ∧ l.Sorted (· ≤ ·) ∧ l.sum = d := by
  induction f generalizing a d l with
  | zero =>
    have he : d = 0 := by omega
    subst d
    exact empty_parts ha
  | succ f ih =>
    by_cases hz : d = 0
    · subst d
      exact empty_parts ha
    rw [enumerate,if_neg hz,List.mem_flatMap]
    constructor
    · rintro ⟨t,ht,h⟩
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have ha' : a ≤ t := by omega
      obtain ⟨hle,hs,heq⟩ := (ih (ha.trans ha') (by omega)).mp hr
      refine ⟨?_,List.sorted_cons.mpr ⟨hle,hs⟩,by rw [List.sum_cons,heq]; omega⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ha'
      exact ha'.trans (hle _ hj)
    cases l with
    | nil => simp [Ne.symm hz]
    | cons t l =>
      rintro ⟨ht,hs,he⟩
      rw [List.sum_cons] at he
      have ha' := ht t (by simp)
      refine ⟨t,List.mem_range'.mpr ⟨t-a,by omega,by omega⟩,List.mem_map.mpr ⟨l,?_,rfl⟩⟩
      exact (ih (ha.trans ha') (by omega)).mpr
        ⟨(List.sorted_cons.mp hs).1,(List.sorted_cons.mp hs).2,by omega⟩

def partitions (d : ℕ) := enumerate d 1 d

theorem mem_partitions : l ∈ partitions d ↔ Parts d l := by
  rw [partitions,mem_enumerate (by decide) le_rfl]
  exact ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2⟩,fun h ↦ ⟨h.positive,h.sorted,h.sum⟩⟩

end FiniteHilbert.BinaryForms.Exact
