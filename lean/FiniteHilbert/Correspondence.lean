import FiniteHilbert.PresentationComponents
import FiniteHilbert.Cardinality
import HilbertModality.TransportProof

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

/-!
# Comparing the two geometric models on arbitrary unions of orbits

This combines the dimension theorem of HilbertModality with closure
and irreducibility. Dimensions of arbitrary subsets are those of their
Zariski closures. No constructibility or equidimensionality is assumed.
-/

variable {H : HF}

theorem counterpart (S : Set (Classes H)) :
    idealCounterpart H (laws S) = Space.J '' (classOf ⁻¹' S) := by
  ext J
  constructor
  · rintro ⟨b,hb,hp⟩
    let K : Space H := ⟨J,hp.2.1⟩
    let c : Locus H := ⟨b,hp.1⟩
    refine ⟨K,?_,rfl⟩
    change classOf K ∈ S
    rw [classOf_eq (K := K) (b := c) hp]
    exact (mem_laws _ c).mp hb
  rintro ⟨K,hk,rfl⟩
  exact ⟨(law K).val,(mem_laws _ (law K)).mpr hk,law_presents K⟩

theorem dimension (S : Set (Classes H)) :
    lawDim (laws S) + natDim (embDim H * radicalDim H) =
      idealDim H (Space.J '' (classOf ⁻¹' S)) + natDim (radicalDim H ^ 2) := by
  rw [← counterpart]
  apply transportShift H _ (laws_subset S)
  intro b hb z hz
  obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
  exact Set.mem_iUnion₂.mpr ⟨a,ha,lawOrbit_trans ho hz⟩

theorem closure_toLaws (S : Set (Classes H)) :
    toLaws (closure (classOf ⁻¹' S)) = X H ∩ lawClosure (laws S) := by
  apply Set.Subset.antisymm
  · intro b hb
    obtain ⟨a,⟨K,hk,rfl⟩,ho⟩ := Set.mem_iUnion₂.mp hb
    let c : Locus H := ⟨b,orbit_subset _ ho⟩
    exact ⟨c.property,closure_to_laws (S := S) (K := K) (b := c)
      ((eq_ofLaw_iff (classOf K) c).mpr ho) hk⟩
  intro b hb
  let c : Locus H := ⟨b,hb.1⟩
  obtain ⟨K,hk⟩ := classOf_surjective H (ofLaw c)
  exact (mem_laws _ c).mpr ⟨K,closure_to_ideals (K := K) (b := c) hk hb.2,hk⟩

theorem closure_toIdeals (S : Set (Classes H)) :
    toIdeals H (X H ∩ lawClosure (laws S)) = closure (classOf ⁻¹' S) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro K ⟨b,hb,ho⟩
    exact closure_to_ideals (K := K) (b := ⟨b,hb.1⟩)
      ((eq_ofLaw_iff (classOf K) ⟨b,hb.1⟩).mpr ho) hb.2
  rw [← closure_toLaws]
  exact ideals_unit _

/-- One incidence comparison, for all collections of unmarked algebras. -/
theorem correspondence (S : Set (Classes H)) :
    (lawDim (laws S) + natDim (embDim H * radicalDim H) =
      idealDim H (Space.J '' (classOf ⁻¹' S)) + natDim (radicalDim H ^ 2)) ∧
    toLaws (closure (classOf ⁻¹' S)) = X H ∩ lawClosure (laws S) ∧
    toIdeals H (X H ∩ lawClosure (laws S)) = closure (classOf ⁻¹' S) ∧
    (IsIrreducible (classOf ⁻¹' S) ↔ (equations (laws S)).IsPrime) :=
  ⟨dimension S,closure_toLaws S,closure_toIdeals S,irreducible_iff S⟩

/-- At positive modality there are
continuum many unmarked algebras. This includes the empty-locus convention. -/
theorem continuum_iff_modality (H : HF) :
    Nonempty (Classes H ≃ ℂ) ↔ ModalityAtLeast H 1 := by
  have hf : Finite (Classes H) ↔ ¬ ModalityAtLeast H 1 :=
    (classes_finite_iff H).trans (finitelyManyClasses_iff_not_one H)
  rw [← not_iff_not]
  rw [← hf]
  constructor
  · intro hn
    by_contra h
    exact hn (infinite_classes_continuum (not_finite_iff_infinite.mp h))
  rintro h ⟨e⟩
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ))
    (Finite.of_surjective e e.surjective)

end FiniteHilbert.Presentation
