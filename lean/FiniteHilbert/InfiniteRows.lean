import FiniteHilbert.PairDimension
import FiniteHilbert.UniformValency

/-!
# Two parameters detected by infinitely many infinite fibres

For class spaces of modality at most one, this criterion is
symmetric in the two projections. No invariance hypothesis on
the relation is needed.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {H K : HF} {R : Classes H → Classes K → Prop}

def infiniteRows (R : Classes H → Classes K → Prop) :=
  {a | {b | R a b}.Infinite}

theorem infiniteRows_constructible (h : ConstructibleRel R) :
    Constructible (infiniteRows R) := by
  simpa only [infiniteRows,Set.encard_eq_top_iff] using h.card_locus ⊤

theorem InvariantRelation.infiniteRows_fixed (h : InvariantRelation k R) :
    FixedFamily k ∅ (infiniteRows R) := by
  intro σ hσ a ha
  apply Set.Infinite.mono _ (Set.Infinite.image (twistOrder σ K).injective.injOn ha)
  rintro _ ⟨b,hb,rfl⟩
  exact h σ hσ _ _ hb

theorem InvariantRelation.member_iff [Countable k] (h : InvariantRelation k R)
    (hr : ConstructibleRel R) (a : Classes H) :
    a ∈ infiniteRows R ↔ ∃ b, R a b ∧ count (classField k a) b ≠ 0 := by
  letI := classField_countable k a
  change ¬ {b | R a b}.Finite ↔ _
  rw [(h.flip.fixed_fibre a).finite_iff (hr.section_right a)]
  simp only [not_forall,Set.mem_setOf_eq,exists_prop]

theorem pairDimension_two_iff (hr : ConstructibleRel R)
    (ha : ModalityAtMost H 1) (hb : ModalityAtMost K 1) :
    pairDimension R = natDim 2 ↔ (infiniteRows R).Infinite := by
  obtain ⟨k,hk,h⟩ := hr.countable_base
  have he : pairDimension R = natDim 2 ↔ natDim 2 ≤ pairDimension R :=
    ⟨fun he ↦ he.ge,fun hl ↦ le_antisymm (pairDimension_le hr ha hb) hl⟩
  rw [he,h.dimension hr]
  have hs := h.infiniteRows_fixed.finite_iff (infiniteRows_constructible hr)
  constructor
  · rintro ⟨a,b,hab,he⟩ hf
    have hu := count_upper ha k a
    have hv := count_upper hb (classField k a) b
    have hz := hs.mp hf a ((h.member_iff hr a).mpr ⟨b,hab,by omega⟩)
    omega
  intro hi
  obtain ⟨a,hn⟩ := not_forall.mp (mt hs.mpr hi)
  obtain ⟨ha',hn⟩ := _root_.not_imp.mp hn
  obtain ⟨b,hab,hm⟩ := (h.member_iff hr a).mp ha'
  have hu := count_upper ha k a
  have hv := count_upper hb (classField k a) b
  exact ⟨a,b,hab,by omega⟩

theorem infiniteRows_flip (hr : ConstructibleRel R)
    (ha : ModalityAtMost H 1) (hb : ModalityAtMost K 1) :
    (infiniteRows R).Infinite ↔ (infiniteRows (fun b a ↦ R a b)).Infinite := by
  rw [← pairDimension_two_iff hr ha hb,← pairDimension_two_iff hr.flip hb ha]
  have he := pairDimension_flip_iff hr 2
  exact ⟨fun h ↦ le_antisymm (pairDimension_le hr.flip hb ha) (he.mpr h.ge),
    fun h ↦ le_antisymm (pairDimension_le hr ha hb) (he.mp h.ge)⟩

end FiniteHilbert.Parameters
