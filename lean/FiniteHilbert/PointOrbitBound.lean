import FiniteHilbert.PointOrbits
import FiniteHilbert.BoundedDescent

/-!
# A small field meeting every orbit of a finite tuple

At each new coordinate at most one transcendental number has to be
added to the field already chosen. This works even when the ambient
transcendence degree is finite.
-/

noncomputable section
open Cardinal
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ)

theorem fieldOf_card {B : Set ℂ} (hB : B.Countable) : #(fieldOf k B) = #k := by
  refine le_antisymm ?_ (mk_le_mk_of_subset (base_le k B))
  let L := (IntermediateField.adjoin k B).toSubfield
  rw [← fieldOf_adjoin]
  have he : (fieldOf L ∅ : Set ℂ) = {z | IsAlgebraic L z} :=
    Set.ext fun _ ↦ mem_algebraic_iff L
  change #↥(fieldOf L ∅ : Set ℂ) ≤ #k
  rw [he,Set.coe_setOf,Algebraic.cardinalMk_of_infinite]
  exact (IntermediateField.cardinalMk_adjoin_le k B).trans
    (max_le (max_le le_rfl (hB.le_aleph0.trans (aleph0_le_mk _))) (aleph0_le_mk _))

/-- A single finite set of parameters suffices up to conjugation. -/
theorem finite_parameters_for_orbits (ι : Type) [Fintype ι] :
    ∃ B : Set ℂ, B.Finite ∧ ∀ x : ι → ℂ, ∃ σ, Fixes k ∅ σ ∧
      Set.range (σ ∘ x) ⊆ fieldOf k B := by
  refine Fintype.induction_empty_option (P := fun α _ ↦
      ∃ B : Set ℂ, B.Finite ∧ ∀ x : α → ℂ, ∃ σ, Fixes k ∅ σ ∧
        Set.range (σ ∘ x) ⊆ fieldOf k B) ?_ ?_ ?_ ι
  · intro α β _ e ih
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B,hB,fun x ↦ ?_⟩
    obtain ⟨σ,hσ,hx⟩ := h (x ∘ e)
    rw [← Function.comp_assoc,e.surjective.range_comp] at hx
    exact ⟨σ,hσ,hx⟩
  · exact ⟨∅,Set.finite_empty,fun x ↦ ⟨_,Fixes.refl k ∅,by rintro _ ⟨i,_⟩; cases i⟩⟩
  · intro α _ ih
    obtain ⟨B,hB,h⟩ := ih
    by_cases hn : ∃ z, z ∉ fieldOf k B
    · obtain ⟨z,hz⟩ := hn
      refine ⟨insert z B,hB.insert z,fun x ↦ ?_⟩
      obtain ⟨σ,hσ,hx⟩ := h (x ∘ some)
      have hle := fieldOf_mono k (Set.subset_insert z B)
      by_cases ht : σ (x none) ∈ fieldOf k B
      · refine ⟨σ,hσ,?_⟩
        rintro _ ⟨i,rfl⟩
        cases i with
        | none => exact hle ht
        | some i => exact hle (hx (Set.mem_range_self i))
      have hsub := fieldOf_le hx
      obtain ⟨τ,hτ,he⟩ := conjugate_transcendentals (fun ha ↦ ht (hsub ha))
        (fun ha ↦ hz (hsub ha))
      refine ⟨_,hσ.trans (hτ.mono (Set.empty_subset _)),?_⟩
      rintro _ ⟨i,rfl⟩
      cases i with
      | none => exact he.symm ▸ subset_fieldOf k _ (Set.mem_insert _ _)
      | some i =>
        change τ (σ (x (some i))) ∈ fieldOf k (insert z B)
        rw [hτ.2 (σ (x (some i))) (Set.mem_range_self i)]
        exact hle (hx (Set.mem_range_self i))
    push_neg at hn
    exact ⟨B,hB,fun _ ↦ ⟨_,Fixes.refl k ∅,fun _ _ ↦ hn _⟩⟩


/-- Uniform cardinal bound for the number of orbits at each level.
No constructibility or stability is required for this direction. -/
theorem pointOrbits_le {ι : Type} [Fintype ι] (S : Set (ι → ℂ)) (r : ℕ) :
    #↥(pointOrbits k S r) ≤ #k := by
  obtain ⟨B,hB,h⟩ := finite_parameters_for_orbits k ι
  let f := fun y : ι → fieldOf k B ↦ conjugates k (fun i ↦ (y i).val)
  have hs : pointOrbits k S r ⊆ Set.range f := by
    rintro _ ⟨x,_,rfl⟩
    obtain ⟨σ,hσ,hx'⟩ := h x
    exact ⟨fun i ↦ ⟨_,hx' (Set.mem_range_self i)⟩,hσ.conjugates_eq x⟩
  refine (mk_le_mk_of_subset hs).trans ((mk_range_le ..).trans ?_)
  rw [mk_arrow,lift_id,lift_id,mk_fintype ι,fieldOf_card k hB.countable]
  exact power_nat_le (aleph0_le_mk _)

end FiniteHilbert.Parameters
