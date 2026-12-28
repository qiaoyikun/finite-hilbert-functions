import FiniteHilbert.IndependentOrbits

/-!
# Descent for forms whose equal-weight support points are conjugate

Stability of the weighted support is a coefficient test. Transitivity
on points of each weight gives transitivity on the corresponding marks.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {hd : 2 ≤ d} {m t : ℕ}

theorem coefficients_of_stable
    (h : ∀ σ, Fixes k ∅ σ → ∀ i, ∃ j, σ (u i) = u j ∧ mult u i = mult u j) :
    coefficientField k u = k := by
  refine le_antisymm ?_ (base_le_coefficientField _ _)
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  have hb : bag (σ ∘ u) = bag u := by
    apply Multiset.eq_of_le_of_card_le _ (by simp [bag])
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ bag (σ ∘ u)
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨j,he,hm⟩ := h σ hσ i
      rw [Marked.count_at,Marked.mult_map,Function.comp_apply,he,Marked.count_at,hm]
    rw [Multiset.count_eq_zero_of_notMem hx]
    exact Nat.zero_le _
  obtain ⟨π,hπ⟩ := bag_eq.mp hb
  exact (fixes_coefficientField.mpr ⟨hσ,π,funext hπ⟩).1 _ hz

structure TransitiveWeights (k : Subfield ℂ) (u : Vec d) : Prop where
  coefficients : coefficientField k u = k
  exchange : ∀ i j, mult u i = mult u j → ∃ σ, Fixes k ∅ σ ∧ σ (u i) = u j

theorem TransitiveWeights.moduli (h : TransitiveWeights k u) (hd : 2 ≤ d) :
    moduliField k ((relationDiagram hd).map u) = k :=
  le_antisymm ((moduli_le_coefficients hd k u).trans h.coefficients.le) (base_le_moduliField _ _)

theorem TransitiveWeights.orbit (h : TransitiveWeights k u) (hd : 2 ≤ d) (i : Fin d) :
    conjugates k (Marked.vector u i) =
      (Marked.vectors u (· = mult u i) : Set (Vec (d+1))) := by
  refine Set.Subset.antisymm (marked_subset (h.moduli hd).le i) ?_
  intro v hv
  obtain ⟨j,hj,rfl⟩ := Marked.mem_vectors.mp hv
  obtain ⟨σ,hσ,he⟩ := h.exchange i j (Eq.symm hj)
  have hh : Fixes (coefficientField k u) ∅ σ := by rw [h.coefficients]; exact hσ
  exact ⟨σ,hσ,vector_of_coefficients hh he⟩


theorem TransitiveWeights.factor (h : TransitiveWeights k u) (hd : 2 ≤ d)
    (ht : Separates u t) (i : Fin d) :
    Irreducible (markedOver (h.moduli hd).le t (· = mult u i)) := by
  apply (marked_irreducible ht _ _).mpr
  refine ⟨i,rfl,fun j hj ↦ ?_⟩
  rw [h.orbit hd]
  exact Marked.mem_vectors.mpr ⟨j,hj,rfl⟩

theorem TransitiveWeights.degree (h : TransitiveWeights k u) (hd : 2 ≤ d)
    (ht : Separates u t) (i : Fin d) :
    (minpoly k (sample u t i)).natDegree = (Marked.vectors u (· = mult u i)).card := by
  rw [marked_degree ht (h.moduli hd).le,h.orbit hd]
  simp

theorem TransitiveWeights.minimum (h : TransitiveWeights k u) (hd : 2 ≤ d)
    (P : ℕ → Prop) {n : ℕ} :
    IsLeast (markDegrees k u P) n ↔
      IsLeast ((fun i ↦ (Marked.vectors u (· = mult u i)).card) '' {i | P (mult u i)}) n := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  rw [least_mark_degree ht.1 (h.moduli hd).le,marked_factor_image,Set.image_image]
  simp only [h.degree hd ht.1]

end FiniteHilbert.BinaryForms
