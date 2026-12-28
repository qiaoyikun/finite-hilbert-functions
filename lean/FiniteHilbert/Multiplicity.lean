import Std.Data.HashMap.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Sparse counting

When aggregating discrete invariants it suffices to check a weighted sum
against every natural-valued test function. This lets each stage merge
identical records before computing the next stage.
-/

open Std Finset
namespace FiniteHilbert.Multiplicity

abbrev Counts (α : Type) [BEq α] [Hashable α] := HashMap α ℕ

variable {α β : Type} [BEq α] [Hashable α] [BEq β] [Hashable β]

def add (m : Counts α) (x : α) (k : ℕ) : Counts α :=
  m.insert x (m.getD x 0 + k)

/-- Apply a partial function and accumulate the weights of equal outputs. -/
def collect (m : Counts α) (g : α → Option β) (d : Counts β) : Counts β :=
  m.keys.foldl (fun s x ↦ match g x with
    | some y => add s y (m.getD x 0)
    | none => s) d

variable [DecidableEq α] [DecidableEq β]

noncomputable def mass (m : Counts α) (f : α → ℕ) : ℕ :=
  ∑ x ∈ m.keys.toFinset, m.getD x 0 * f x

variable [LawfulBEq α] [LawfulBEq β]

theorem empty (f : α → ℕ) : mass ∅ f = 0 := by
  have he : (∅ : Counts α).keys.toFinset = ∅ := by
    ext
    simp [HashMap.mem_keys]
  rw [mass,he,sum_empty]

theorem add_mass (m : Counts α) (x : α) (k : ℕ) (f : α → ℕ) :
    mass (add m x k) f = mass m f + k * f x := by
  let s := insert x m.keys.toFinset
  have he : (add m x k).keys.toFinset = s := by
    ext y
    simp only [s,add,List.mem_toFinset,HashMap.mem_keys,HashMap.mem_insert,mem_insert,beq_iff_eq]
    rw [eq_comm]
  have hs : mass m f = ∑ y ∈ s, m.getD y 0 * f y := by
    apply sum_subset (subset_insert _ _)
    intro y _ hy
    have hn : y ∉ m := fun h ↦ hy (List.mem_toFinset.mpr (HashMap.mem_keys.mpr h))
    rw [HashMap.getD_eq_fallback hn,Nat.zero_mul]
  have hv (y : α) :
      (add m x k).getD y 0 * f y = m.getD y 0 * f y + if x = y then k * f y else 0 := by
    simp only [add,HashMap.getD_insert,beq_iff_eq]
    split
    · subst y
      exact Nat.add_mul _ _ _
    exact (add_zero _).symm
  rw [mass,he,hs]
  simp only [hv,sum_add_distrib,sum_ite_eq,if_pos (show x ∈ s from mem_insert_self _ _)]

theorem collect_mass (m : Counts α) (g : α → Option β) (d : Counts β) (f : β → ℕ) :
    mass (collect m g d) f =
      mass d f + mass m (fun x ↦ ((g x).map f).getD 0) := by
  have hd : m.keys.Nodup :=
    HashMap.distinct_keys.imp (by intro a b h; simpa using h)
  unfold collect
  conv_rhs => rhs; rw [mass,List.sum_toFinset _ hd]
  generalize m.keys = l
  induction l generalizing d with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    cases h : g x <;> simp [add_mass,add_assoc]

theorem value (m : Counts α) (x : α) :
    mass m (fun y ↦ if y = x then 1 else 0) = m.getD x 0 := by
  rw [mass,sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  intro h
  have hn : x ∉ m := fun h' ↦ h (List.mem_toFinset.mpr (HashMap.mem_keys.mpr h'))
  simp [HashMap.getD_eq_fallback hn]

def entries (m : Counts ℕ) : List (ℕ × ℕ) :=
  ((m.keys.toFinset.filter (fun i ↦ 0 < m.getD i 0)).sort (· ≤ ·)).map
    (fun i ↦ (i,m.getD i 0))

theorem entries_sorted (m : Counts ℕ) :
    (entries m).Pairwise (fun a b ↦ a.1 < b.1) := by
  rw [entries,List.pairwise_map]
  exact (sort_sorted (· ≤ ·) _).lt_of_le (sort_nodup _ _)

theorem mem_entries (m : Counts ℕ) (i k : ℕ) :
    (i,k) ∈ entries m ↔ 0 < k ∧ k = m.getD i 0 := by
  rw [entries,List.mem_map]
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(mem_filter.mp ((mem_sort _).mp hj)).2,rfl⟩
  rintro ⟨h,rfl⟩
  refine ⟨i,(mem_sort _).mpr (mem_filter.mpr ⟨List.mem_toFinset.mpr
    (HashMap.mem_keys.mpr ?_),h⟩),rfl⟩
  by_contra hn
  rw [HashMap.getD_eq_fallback hn] at h
  exact Nat.lt_irrefl _ h

theorem sum_entries (m : Counts ℕ) :
    ((entries m).map Prod.snd).sum = mass m (fun _ ↦ 1) := by
  let s := m.keys.toFinset.filter (fun i ↦ 0 < m.getD i 0)
  rw [entries,List.map_map]
  change ((s.sort (· ≤ ·)).map (fun i ↦ m.getD i 0)).sum = _
  have he : (s.sort (· ≤ ·)).toFinset = s := by ext; simp
  rw [← List.sum_toFinset _ (sort_nodup _ _),he,mass]
  simp only [Nat.mul_one]
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  exact Nat.eq_zero_of_not_pos (fun h ↦ hn (mem_filter.mpr ⟨hi,h⟩))

def tally {γ : Type} (f : γ → ℕ) (l : List γ) : Counts ℕ :=
  l.foldl (fun m x ↦ add m (f x) 1) ∅

theorem mass_tally {γ : Type} (f : γ → ℕ) (l : List γ) (g : ℕ → ℕ) :
    mass (tally f l) g = (l.map (fun x ↦ g (f x))).sum := by
  have he (m : Counts ℕ) :
      mass (l.foldl (fun d x ↦ add d (f x) 1) m) g =
        mass m g + (l.map (fun x ↦ g (f x))).sum := by
    induction l generalizing m with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons,ih,add_mass,List.map_cons,List.sum_cons,
        Nat.one_mul,add_assoc]
  rw [tally,he,empty,zero_add]

end FiniteHilbert.Multiplicity
