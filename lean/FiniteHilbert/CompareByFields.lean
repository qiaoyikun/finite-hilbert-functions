import FiniteHilbert.FiniteFields
import FiniteHilbert.CodeDimension

/-!
# Comparing modality by field automorphisms

An equivariant relation with finite fibres over the target transfers
lower bounds on modality within the ambient transcendence degree.
There are no hypotheses on orbit
dimension, continuity or constructibility of the correspondence.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {H G : HF}
  {R : Classes H → Classes G → Prop} {a : Classes H} {b : Classes G}

def InvariantRelation (k : Subfield ℂ) (R : Classes H → Classes G → Prop) : Prop :=
  ∀ σ, Fixes k ∅ σ → ∀ a b, R a b → R (twistOrder σ H a) (twistOrder σ G b)

theorem InvariantRelation.fixed_fibre (h : InvariantRelation k R) (b : Classes G) :
    FixedFamily (classField k b) ∅ {a | R a b} := by
  apply FixedFamily.over_class (k := k) (a := b)
  intro σ hσ hb c hc
  have he := h σ hσ c b hc
  rwa [hb] at he

theorem InvariantRelation.field_le (h : InvariantRelation k R)
    (hf : {a | R a b}.Finite) (hab : R a b) : classField k a ≤ classField k b :=
  (relative_zero_iff k b a).mp ((h.fixed_fibre b).zero_of_finite hf hab)

theorem InvariantRelation.modality_of_available (h : InvariantRelation k R)
    (hs : ∀ a, ∃ b, R a b) (hf : ∀ b, {a | R a b}.Finite) {r : ℕ}
    (hav : Available k r) (hr : ModalityAtLeast H r) : ModalityAtLeast G r := by
  obtain ⟨a,rfl⟩ := (modality_over k H r).mp ⟨hr,hav⟩
  obtain ⟨b,hb⟩ := hs a
  exact modalityAtLeast_mono (count_mono_of_field (h.field_le (hf b) hb)) (modality_count k b)

theorem InvariantRelation.modality [Countable k] (h : InvariantRelation k R) (hs : ∀ a, ∃ b, R a b)
    (hf : ∀ b, {a | R a b}.Finite) {r : ℕ} (hr : ModalityAtLeast H r) :
    ModalityAtLeast G r :=
  h.modality_of_available hs hf (available_countable k r) hr

theorem equivariant_modality [Countable k] (f : Classes H ≃ Classes G)
    (h : ∀ σ, Fixes k ∅ σ → ∀ a, f (twistOrder σ H a) = twistOrder σ G (f a))
    (r : ℕ) : ModalityAtLeast H r ↔ ModalityAtLeast G r := by
  rw [modality_iff k H,modality_iff k G]
  have he (a : Classes H) : count k (f a) = count k a :=
    count_eq_of_field (field_eq_of_equivalence f h a)
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨f a,he a⟩
  rintro ⟨b,rfl⟩
  exact ⟨f.symm b,(he _).symm.trans (congrArg _ (f.apply_symm_apply b))⟩

end FiniteHilbert.Parameters
