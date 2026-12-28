import FiniteHilbert.SupportWeights

/-!
# The multiplicity partition of a binary form

Sort the multiset of positive weights of support points. It is useful
to fold a list at a fixed degree, even before sorting it.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}

def weights (u : Vec d) := (support u).val.map (weightAt u)

def folded (d : ℕ) (l : List ℕ) := l.toFinset.image (fun n ↦ min n (d-n))

theorem weight_card (u : Vec d) : (weights u).card = distinct u := by
  rw [weights,Multiset.card_map,Finset.card_val]
  rfl

theorem weight_sum (u : Vec d) : (weights u).sum = d := weightAt_sum u

theorem mem_weights : m ∈ weights u ↔ ∃ i, mult u i = m := by
  rw [weights,Multiset.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨i,rfl⟩ := mem_support.mp (show z ∈ support u from hz)
    exact ⟨i,he⟩
  rintro ⟨i,hi⟩
  exact ⟨u i,belongs u i,hi⟩

theorem profile (he : weights u = weights v) : SameProfile u v := by
  refine ⟨by rw [← weight_card,he,weight_card],?_⟩
  funext i
  have h := congrArg (fun s : Multiset ℕ ↦
    (s.map (fun n ↦ if n = i then 1 else 0)).sum) he
  simp only [weights,Multiset.map_map] at h
  rw [weightCount_sum,weightCount_sum]
  exact h

theorem length_of (he : weights u = ↑l) : distinct u = l.length := by
  rw [← weight_card,he,Multiset.coe_card]

theorem folded_of (he : weights u = ↑l) : sizes u = folded d l := by
  ext j
  rw [folded,Finset.mem_image,mem_sizes]
  simp only [List.mem_toFinset,← Multiset.mem_coe,← he,mem_weights]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  rintro ⟨m,⟨i,rfl⟩,rfl⟩
  exact ⟨i,rfl⟩

structure Parts (d : ℕ) (l : List ℕ) : Prop where
  positive : ∀ a ∈ l, 0 < a
  sorted : l.Sorted (· ≤ ·)
  sum : l.sum = d

theorem exists_list (u : Vec d) : ∃ l, Parts d l ∧ weights u = ↑l := by
  let l := (weights u).sort (· ≤ ·)
  have he : weights u = ↑l := (Multiset.sort_eq _ _).symm
  refine ⟨l,⟨?_,Multiset.sort_sorted _ _,?_⟩,he⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := mem_weights.mp (he.symm ▸ (Multiset.mem_coe.mpr ha))
    exact mult_pos u i
  rw [← Multiset.sum_coe,← he,weight_sum]

end FiniteHilbert.BinaryForms.Exact
