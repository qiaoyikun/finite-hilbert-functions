import FiniteHilbert.ExtendEmbedding
import FiniteHilbert.FiniteExtension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect

/-!
# Degree of the field of a finite tuple

All subfields are allowed. Restricting an embedding to the generators
identifies it with a conjugate of the tuple.
-/

noncomputable section
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {ι : Type} {x : ι → ℂ}

def conjugates (k : Subfield ℂ) (x : ι → ℂ) : Set (ι → ℂ) :=
  {y | ∃ σ, Fixes k ∅ σ ∧ σ ∘ x = y}

theorem conjugates_finite_extension [Finite ι] (h : (conjugates k x).Finite) :
    FiniteDimensional k (IntermediateField.adjoin k (Set.range x)) := by
  refine IntermediateField.finiteDimensional_adjoin ?_
  rintro _ ⟨i,rfl⟩
  apply IsAlgebraic.isIntegral
  rw [← mem_algebraic_iff]
  apply algebraic_of_finite (h.image (fun y ↦ y i))
  exact fun σ hσ ↦ ⟨σ ∘ x,⟨σ,hσ,rfl⟩,rfl⟩

theorem conjugates_degree_of_finiteDimensional
    (h : FiniteDimensional k (IntermediateField.adjoin k (Set.range x))) :
    Module.finrank k (IntermediateField.adjoin k (Set.range x)) = (conjugates k x).ncard := by
  let E := IntermediateField.adjoin k (Set.range x)
  letI : FiniteDimensional k E := h
  letI : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
  letI : Algebra.IsSeparable k E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let u (i : ι) : E := ⟨x i,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  let f (φ : E →ₐ[k] ℂ) : conjugates k x :=
    ⟨φ ∘ u, by
      obtain ⟨σ,hσ,he⟩ := extend_embedding φ
      exact ⟨σ,hσ,funext fun i ↦ he (u i)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ he
      apply IntermediateField.adjoin_algHom_ext k
      rintro _ ⟨i,rfl⟩
      exact congrFun (congrArg Subtype.val he) i
    · rintro ⟨_,σ,hσ,rfl⟩
      let g : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ hσ.1 _ r.property⟩
      exact ⟨g.comp E.val,Subtype.ext rfl⟩
  rw [← Set.Nat.card_coe_set_eq,← AlgHom.natCard_of_splits k E ℂ
    (fun _ ↦ IsAlgClosed.splits_codomain _)]
  exact Nat.card_congr (Equiv.ofBijective f hf)

theorem conjugates_degree [Finite ι] (h : (conjugates k x).Finite) :
    Module.finrank k (IntermediateField.adjoin k (Set.range x)) = (conjugates k x).ncard :=
  conjugates_degree_of_finiteDimensional (conjugates_finite_extension h)

private theorem field_degree_pos {K E : Type} [Field K] [Field E] [Algebra K E]
    (h : FiniteDimensional K E) : 0 < Module.finrank K E :=
  Module.finrank_pos

theorem conjugates_finite_iff [Finite ι] :
    (conjugates k x).Finite ↔ FiniteDimensional k (IntermediateField.adjoin k (Set.range x)) := by
  refine ⟨conjugates_finite_extension,fun h ↦ ?_⟩
  rw [← Set.finite_coe_iff]
  have hp : 0 < Nat.card (conjugates k x) := by
    rw [Set.Nat.card_coe_set_eq,← conjugates_degree_of_finiteDimensional h]
    exact field_degree_pos (K := k) (E := IntermediateField.adjoin k (Set.range x)) h
  exact (Nat.card_pos_iff.mp hp).2

/-- In characteristic zero the fixed field in ℂ is the given subfield. -/
theorem fixed_iff_mem {z : ℂ} :
    (∀ σ, Fixes k ∅ σ → σ z = z) ↔ z ∈ k := by
  refine ⟨fun h ↦ ?_,fun hz _ hσ ↦ hσ.1 _ hz⟩
  let v : Unit → ℂ := fun _ ↦ z
  have he : conjugates k v = {v} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨σ,hσ,rfl⟩
      exact Set.mem_singleton_iff.mpr (funext fun _ ↦ h σ hσ)
    rintro _ rfl
    exact ⟨RingEquiv.refl _,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,rfl⟩
  have hf : (conjugates k v).Finite := he ▸ Set.finite_singleton _
  have hd := conjugates_degree hf
  rw [he,Set.ncard_singleton,IntermediateField.finrank_eq_one_iff] at hd
  have hz : z ∈ IntermediateField.adjoin k (Set.range v) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self ())
  rw [hd,IntermediateField.mem_bot] at hz
  obtain ⟨x,rfl⟩ := hz
  exact x.property


/-- Pointwise fixation of the field is equivalent to fixation of the generators. -/
theorem fixes_adjoin_iff {σ : ℂ ≃+* ℂ} {B : Set ℂ} :
    Fixes (IntermediateField.adjoin k B).toSubfield ∅ σ ↔ Fixes k B σ := by
  refine ⟨fun h ↦ ⟨fun z hz ↦ h.1 z ?_,fun z hz ↦ h.1 z ?_⟩,fun h ↦ ?_⟩
  · exact IntermediateField.adjoin_contains_field_as_subfield B k hz
  · exact IntermediateField.subset_adjoin k B hz
  let E := IntermediateField.adjoin k B
  let g : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun r ↦ h.1 _ r.property⟩
  have he : g.comp E.val = E.val :=
    IntermediateField.adjoin_algHom_ext k (fun z hz ↦ h.2 z hz)
  exact ⟨fun z hz ↦ DFunLike.congr_fun he ⟨z,hz⟩,fun _ hz ↦ hz.elim⟩

theorem mem_generated_iff {z : ℂ} {B : Set ℂ} :
    z ∈ (IntermediateField.adjoin k B).toSubfield ↔ ∀ σ, Fixes k B σ → σ z = z := by
  rw [← fixed_iff_mem]
  simp_rw [fixes_adjoin_iff]

end FiniteHilbert.Parameters
