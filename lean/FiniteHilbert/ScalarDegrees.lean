import FiniteHilbert.ScalarConstraints

/-! Two degrees suffice. If a degree below the bound is not
itself prescribed, using the full bound strictly increases the
available number of support points. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Common
open scoped Classical ENat
open BinaryForms BinaryForms.Common
variable {n e r l s j : ℕ} {u v : Vec r} {J : Finset ℕ}

def candidates (n : ℕ) (J : Finset ℕ) : Finset ℕ :=
  ({n,J.sup id} : Finset ℕ).filter fun r ↦ demand (J.erase r) ≤ r ∧ 2 ≤ limit r J

def maxRoots (n : ℕ) (J : Finset ℕ) := (candidates n J).sup fun r ↦ limit r J

theorem mem_candidates :
    r ∈ candidates n J ↔ (r = n ∨ r = J.sup id) ∧ Possible r J := by
  simp only [candidates,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Possible]

theorem card_candidates (n : ℕ) (J : Finset ℕ) : (candidates n J).card ≤ 2 := by
  refine (Finset.card_filter_le _ _).trans ?_
  simpa using Finset.card_insert_le n ({J.sup id} : Finset ℕ)

theorem candidate_le (hv : Labels n J) (hr : r ∈ candidates n J) : r ≤ n := by
  rcases (mem_candidates.mp hr).1 with rfl | rfl
  · exact le_rfl
  exact Finset.sup_le fun j hj ↦ (hv j hj).2

theorem dominate (hv : Labels n J) (hr : r ≤ n) (hp : Possible r J) :
    r ∈ candidates n J ∨ (n ∈ candidates n J ∧ limit r J < limit n J) := by
  by_cases he : r = n
  · exact .inl (mem_candidates.mpr ⟨.inl he,hp⟩)
  by_cases hj : r ∈ J
  · have h₁ : J.sup id ≤ r := Finset.sup_le fun j hj ↦ degree_bound hv hp hj
    have h₂ : r ≤ J.sup id := Finset.le_sup (f := id) hj
    exact .inl (mem_candidates.mpr ⟨.inr (le_antisymm h₂ h₁),hp⟩)
  have hn : n ∉ J := fun h ↦ he (le_antisymm hr (degree_bound hv hp h))
  right
  rw [mem_candidates]
  refine ⟨⟨Or.inl rfl,?_⟩,?_⟩ <;>
    simp only [Possible,limit,capacity,Finset.erase_eq_of_notMem hj,
      Finset.erase_eq_of_notMem hn] at hp ⊢ <;> omega

theorem max_bound (hv : Labels n J) (hr : r ≤ n) (hp : Possible r J) :
    limit r J ≤ maxRoots n J := by
  rcases dominate hv hr hp with h | ⟨h,he⟩
  · exact Finset.le_sup (f := fun r ↦ limit r J) h
  exact he.le.trans (Finset.le_sup (f := fun r ↦ limit r J) h)

theorem maximal_degree (hn : (candidates n J).Nonempty) :
    ∃ r ∈ candidates n J, maxRoots n J = limit r J :=
  Finset.exists_mem_eq_sup _ hn _

theorem unique_at_bound (hv : Labels n J) (hl : maxRoots n J ≤ 2)
    (hr : r ≤ n) (hp : Possible r J) : r ∈ candidates n J ∧ limit r J = 2 := by
  have ht := hp.2
  have hb := max_bound hv hr hp
  rcases dominate hv hr hp with h | ⟨h,he⟩
  · exact ⟨h,by omega⟩
  have hh := max_bound hv le_rfl (mem_candidates.mp h).2
  omega

end FiniteHilbert.LongScalar.Common
