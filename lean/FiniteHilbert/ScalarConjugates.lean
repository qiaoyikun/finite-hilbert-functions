import FiniteHilbert.PointOrbits

/-! Specialize the tuple conjugacy and degree results to scalars. -/
noncomputable section
namespace FiniteHilbert.Parameters

open IntermediateField Module
variable {k : Subfield ℂ} {x y : ℂ} {S T : Set ℂ} {σ : ℂ ≃+* ℂ}

def scalarOrbit (k : Subfield ℂ) (x : ℂ) := {y | ∃ σ, Fixes k ∅ σ ∧ σ x = y}

theorem self_scalar (k : Subfield ℂ) (x : ℂ) : x ∈ scalarOrbit k x :=
  ⟨_,Fixes.refl k ∅,rfl⟩

theorem scalar_symm (h : y ∈ scalarOrbit k x) : x ∈ scalarOrbit k y := by
  obtain ⟨σ,hσ,rfl⟩ := h
  exact ⟨_,hσ.symm,σ.symm_apply_apply _⟩

theorem scalar_tuple (k : Subfield ℂ) (x : ℂ) :
    conjugates k (fun _ : Unit ↦ x) = (fun z _ ↦ z) '' scalarOrbit k x := by
  ext u
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
  rintro ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
  exact ⟨σ,hσ,rfl⟩

theorem scalar_degree (h : (scalarOrbit k x).Finite) :
    FiniteDimensional k (adjoin k {x}) ∧ finrank k (adjoin k {x}) = (scalarOrbit k x).ncard := by
  have hf : (conjugates k (fun _ : Unit ↦ x)).Finite := by
    rw [scalar_tuple]
    exact h.image _
  have he := conjugates_degree hf
  have hd := conjugates_finite_extension hf
  rw [Set.range_const] at hd
  rw [Set.range_const,scalar_tuple,Set.ncard_image_of_injective _
    (fun _ _ e ↦ congrFun e ())] at he
  exact ⟨hd,he⟩

theorem scalar_one : (scalarOrbit k x).ncard = 1 ↔ x ∈ k := by
  rw [Set.ncard_eq_one,← fixed_iff_mem]
  constructor
  · rintro ⟨a,h⟩ σ hσ
    exact (Set.mem_singleton_iff.mp (h.le ⟨σ,hσ,rfl⟩)).trans
      (Set.mem_singleton_iff.mp (h.le (self_scalar _ _))).symm
  intro h
  refine ⟨x,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (self_scalar _ _))⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact h σ hσ

end FiniteHilbert.Parameters
