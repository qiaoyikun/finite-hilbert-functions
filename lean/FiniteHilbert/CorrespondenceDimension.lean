import FiniteHilbert.CompareByFields
import FiniteHilbert.CodeRelations
import FiniteHilbert.FiniteCoefficients

/-!
# Dimension estimates for constructible relations between classes

The relation may compare different Hilbert functions. We recover a
countable field of definition from its graph on coefficient tuples.
No choice of a morphism on representatives is required.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Moduli

variable {H G : HF} {S : Set (Classes H)} {R : Classes H → Classes G → Prop}

theorem Constructible.countable_base (hs : Constructible S) :
    ∃ k : Subfield ℂ, Countable k ∧ FixedFamily k ∅ S := by
  obtain ⟨k,hk,h⟩ := Parameters.countable_base (code_constructible_iff.mpr hs)
  refine ⟨k,hk,fun σ hσ a ha ↦ ?_⟩
  obtain ⟨b,hb,he⟩ := h σ hσ _ ⟨a,ha,rfl⟩
  exact code_injective (he.trans (code_twist σ a).symm) ▸ hb

theorem Constructible.maximum_count (hs : Constructible S) (hn : S.Nonempty) :
    ∃ (k : Subfield ℂ) (r : ℕ), Countable k ∧ FixedFamily k ∅ S ∧
      affineDim (code '' S) = natDim r ∧ IsGreatest (count k '' S) r := by
  obtain ⟨k,hk,h⟩ := hs.countable_base
  obtain ⟨r,hr⟩ := Fibers.affine_nat (hn.image code)
  refine ⟨k,r,hk,h,hr,(h.code_dimension hs r).mp hr.ge,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact natDim_le_natDim.mp (((h.code_dimension hs _).mpr ⟨a,ha,rfl⟩).trans_eq hr)

theorem ConstructibleRel.countable_base (hr : ConstructibleRel R) :
    ∃ k : Subfield ℂ, Countable k ∧ InvariantRelation k R := by
  obtain ⟨k,hk,h⟩ := Parameters.countable_base (code_relation_iff.mpr hr)
  refine ⟨k,hk,fun σ hσ a b hab ↦ ?_⟩
  have he := h σ hσ (Sum.elim (code a) (code b)) ((pairCodes_iff R a b).mpr hab)
  rw [← pairCodes_iff R,code_twist,code_twist]
  exact he

theorem ConstructibleRel.modality (hr : ConstructibleRel R) (hs : ∀ a, ∃ b, R a b)
    (hf : ∀ b, {a | R a b}.Finite) {r : ℕ} (h : ModalityAtLeast H r) :
    ModalityAtLeast G r := by
  obtain ⟨k,hk,he⟩ := hr.countable_base
  exact he.modality hs hf h

theorem ConstructibleRel.modality_of_fibre_bound (hr : ConstructibleRel R)
    (hs : ∀ a, ∃ b, R a b) {d r : ℕ}
    (hf : ∀ b, ¬ natDim (d+1) ≤ affineDim (code '' {a | R a b}))
    (h : ModalityAtLeast H (r+d)) : ModalityAtLeast G r := by
  obtain ⟨k,hk,he⟩ := hr.countable_base
  obtain ⟨a,ha⟩ := (Parameters.modality_iff k H _).mp h
  obtain ⟨b,hb⟩ := hs a
  have hd := ((he.fixed_fibre b).code_dimension (hr.flip.section_right b) _).mpr ⟨a,hb,rfl⟩
  have hm : count (classField k b) a ≤ d := by
    by_contra! hn
    exact hf b ((natDim_le_natDim.mpr hn).trans hd)
  apply modalityAtLeast_mono _ (modality_count k b)
  have := count_le_joint k b a
  omega


theorem modality_of_graph (f : Classes H ≃ Classes G)
    (hg : ConstructibleRel (fun a b ↦ f a = b)) (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast G r :=
  ⟨hg.modality (fun _ ↦ ⟨_,rfl⟩) (fun b ↦ (Set.finite_singleton b).preimage f.injective.injOn),
    hg.flip.modality (fun b ↦ ⟨_,f.apply_symm_apply b⟩)
      (fun a ↦ (Set.finite_singleton (f a)).subset fun _ h ↦ Eq.symm h)⟩

end FiniteHilbert.Moduli
