import FiniteHilbert.FibreWitnesses
import FiniteHilbert.ConstructibleCompact

/-!
# Uniform bounds on finite valencies at fixed Hilbert function

The value ⊤ of an extended natural number records continuum many
classes. The argument applies to every constructible correspondence
between two class spaces.
-/

noncomputable section
open HilbertModality
open scoped ENat
namespace FiniteHilbert.Moduli

variable {H K : HF}

/-- Every constructible partition of the classes by countably many
labels takes only finitely many values. -/
theorem finite_labels {α : Type} [Countable α] (f : Classes H → α)
    (hc : ∀ i, Constructible {a | f a = i}) :
    (Set.range f).Finite := by
  cases isEmpty_or_nonempty (Classes H) with
  | inl h => exact Set.finite_range f
  | inr h =>
    obtain ⟨a₀⟩ := h
    let U (i : α) := lawCoordinates '' Presentation.laws {a | f a = i} ∪
      (lawCoordinates '' X H)ᶜ
    have hu (i) : ConstructibleSet (U i) :=
      ConstructibleSet.union (hc i) (constructible_X H).compl
    have he (x : Table H) : ∃ i, x ∈ U i := by
      by_cases hx : x ∈ lawCoordinates '' X H
      · obtain ⟨b,hb,rfl⟩ := hx
        let u : Locus H := ⟨b,hb⟩
        exact ⟨f (ofLaw u),Or.inl (((encodes_law u).mem_iff _).mpr rfl)⟩
      exact ⟨f a₀,Or.inr hx⟩
    obtain ⟨S,hS⟩ := Uniform.finite_cover hu he
    apply S.finite_toSet.subset
    rintro _ ⟨a,rfl⟩
    obtain ⟨i,hi,hx⟩ := hS (lawCoordinates (rep a).val)
    have hf : f a = i := ((encodes_rep a).mem_iff _).mp
      (hx.resolve_right fun hn ↦ hn ⟨_,(rep a).property,rfl⟩)
    exact hf.symm ▸ hi

variable {R : Classes H → Classes K → Prop}

theorem ConstructibleRel.sizes (h : ConstructibleRel R) :
    (Set.range (fun a ↦ {b | R a b}.encard)).Finite :=
  finite_labels _ h.card_locus

theorem ConstructibleRel.uniform_bound (h : ConstructibleRel R) :
    ∃ N : ℕ, ∀ a, {b | R a b}.encard ≤ N ∨ Nonempty ({b // R a b} ≃ ℂ) := by
  obtain ⟨N,hN⟩ := (h.sizes.image ENat.toNat).bddAbove
  refine ⟨N,fun a ↦ ?_⟩
  by_cases hf : {b | R a b}.Finite
  · left
    have hn : {b | R a b}.encard.toNat ≤ N :=
      hN (Set.mem_image_of_mem _ (Set.mem_range_self a))
    exact (Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨hf,hn⟩)
  exact Or.inr ((h.section_right a).continuum hf)

/-- First incoming, then outgoing, with ⊤ for the continuum. -/
def valencies (a : Classes H) : ℕ∞ × ℕ∞ :=
  ({b | Arrow b a}.encard,{b | Arrow a b}.encard)

theorem valencies_congr (e : Classes H ≃o Classes K) (a : Classes H) :
    valencies (e a) = valencies a := by
  symm
  have e1 : Sources a ≃ Sources (e a) :=
    Equiv.subtypeEquiv e.toEquiv fun _ ↦ (apply_covBy_apply_iff e).symm
  have e2 : Targets a ≃ Targets (e a) :=
    Equiv.subtypeEquiv e.toEquiv fun _ ↦ (apply_covBy_apply_iff e).symm
  exact Prod.ext (ENat.card_congr e1) (ENat.card_congr e2)

theorem valency_locus (H : HF) (p : ℕ∞ × ℕ∞) :
    Constructible {a : Classes H | valencies a = p} := by
  convert ((hasse_graph H).flip.card_locus p.1).inter ((hasse_graph H).card_locus p.2) using 1
  exact Set.ext fun _ ↦ Prod.ext_iff

theorem finite_valencies (H : HF) :
    (Set.range (valencies (H := H))).Finite :=
  finite_labels _ (valency_locus H)

theorem valency_bound (H : HF) :
    ∃ N : ℕ, ∀ a : Classes H,
      ((valencies a).1 ≤ N ∨ Nonempty (Sources a ≃ ℂ)) ∧
      ((valencies a).2 ≤ N ∨ Nonempty (Targets a ≃ ℂ)) := by
  obtain ⟨m,hm⟩ := (hasse_graph H).flip.uniform_bound
  obtain ⟨n,hn⟩ := (hasse_graph H).uniform_bound
  exact ⟨max m n,fun a ↦
    ⟨(hm a).imp_left fun h ↦ h.trans (ENat.coe_le_coe.mpr (le_max_left _ _)),
     (hn a).imp_left fun h ↦ h.trans (ENat.coe_le_coe.mpr (le_max_right _ _))⟩⟩

end FiniteHilbert.Moduli
