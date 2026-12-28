import FiniteHilbert.MarkedHomogeneous
import FiniteHilbert.MarkedConjugates
import FiniteHilbert.InvariantCoordinates

/-! A common field of definition of controlled degree over the field of moduli. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open FiniteHilbert.Parameters FiniteHilbert.Descent
variable (hd : 2 ≤ d) (k : Subfield ℂ) {P : ℕ → Prop} {i : Fin d}

theorem conjugates_subset (hi : P (mult u i)) :
    conjugates (moduliField k ((relationDiagram hd).map u)) (vector u i) ⊆
      (vectors u P : Set (Vec (d+1))) := by
  rintro _ ⟨σ,hs,rfl⟩
  have h := (fixes_moduliField.mp hs).2
  rw [twist σ hd] at h
  change σ ∘ vector u i ∈ vectors u P
  rw [← vector_map]
  exact (occurs (relationDiagram hd) (P := P) (i := i) (u := σ ∘ u)
    (by rwa [mult_map])).mpr h

theorem extension (hi : P (mult u i)) :
    let M := moduliField k ((relationDiagram hd).map u)
    let E := IntermediateField.adjoin M (Set.range (vector u i))
    FiniteDimensional M E ∧ Module.finrank M E ≤ (vectors u P).card ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  let M := moduliField k ((relationDiagram hd).map u)
  let E := IntermediateField.adjoin M (Set.range (vector u i))
  have hs := conjugates_subset hd k hi
  have hf := (vectors u P).finite_toSet.subset hs
  refine ⟨conjugates_finite_extension hf,(conjugates_degree hf).trans_le ?_,
    models hd u i E.toSubfield (IntermediateField.subset_adjoin _ _)⟩
  simpa using Set.ncard_le_ncard hs (vectors u P).finite_toSet



theorem descends (hi : P (mult u i)) (hs : vectors u P = {vector u i}) :
    let M := moduliField k ((relationDiagram hd).map u)
    M = (IntermediateField.adjoin k (Set.range (vector u i))).toSubfield ∧
      HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) := by
  let M := moduliField k ((relationDiagram hd).map u)
  have hm : Set.range (vector u i) ⊆ M := by
    rintro _ ⟨j,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have h : σ ∘ vector u i ∈ vectors u P :=
      conjugates_subset hd k hi ⟨σ,hσ,rfl⟩
    exact congrFun (Finset.mem_singleton.mp (hs ▸ h)) j
  let E := IntermediateField.adjoin k (Set.range (vector u i))
  refine ⟨le_antisymm ?_ (IntermediateField.adjoin_le_subfield k _ ?_ hm),models hd u i M hm⟩
  · exact moduliField_le_of_form (IntermediateField.adjoin_contains_field_as_subfield _ k)
      (models hd u i E.toSubfield (IntermediateField.subset_adjoin _ _)).1
  rintro _ ⟨x,rfl⟩
  exact base_le_moduliField _ _ x.property



theorem constant_iff (hi : P (mult u i)) :
    vectors u P = {vector u i} ↔
    ∀ j, P (mult u j) → ∃ σ : Equiv.Perm (Fin d), u ∘ σ ∈ images u ∧ σ i = j := by
  simp_rw [← same_vector]
  constructor
  · intro hs j hj
    exact (Finset.mem_singleton.mp (hs ▸ (show vector u j ∈ vectors u P from
      mem_vectors.mpr ⟨j,hj,rfl⟩))).symm
  intro h
  ext x
  rw [mem_vectors,Finset.mem_singleton]
  exact ⟨fun ⟨j,hj,he⟩ ↦ he.symm.trans (h j hj).symm,fun he ↦ ⟨i,hi,he.symm⟩⟩

theorem distinguished (hu : ∀ j, mult u j = mult u i → u j = u i) :
    let M := moduliField k ((relationDiagram hd).map u)
    M = (IntermediateField.adjoin k (Set.range (vector u i))).toSubfield ∧
      HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) := by
  apply descends hd k (P := fun m ↦ m = mult u i) (i := i) rfl
  apply (constant_iff (P := fun m ↦ m = mult u i) rfl).mpr
  intro j hj
  rw [← same_vector,vector,vector,hu j hj]

end FiniteHilbert.BinaryForms.Marked
