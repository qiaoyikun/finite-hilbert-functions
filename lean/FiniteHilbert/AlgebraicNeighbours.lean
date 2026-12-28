import FiniteHilbert.ParameterMultiplicity
import FiniteHilbert.Neighbours

/-!
# Retaining all finite valencies and infinitely many neighbours otherwise

Over algebraic parameters, restricting each constructible invariant
set of vertices to algebraic classes preserves its extended cardinal.
This compares finite counts exactly. Every infinite side of an
algebraic vertex has precisely |k| algebraic neighbours.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {B : Set ℂ} {S : Set (Classes H)}

theorem FixedFamily.algebraic_of_finite (hs : FixedFamily k B S)
    (ha : B ⊆ fieldOf k ∅) (hf : S.Finite) {a : Classes H} (hx : a ∈ S) :
    count k a = 0 := by
  rw [← code_rank,trSize_zero_iff k (Set.finite_range _)]
  rintro _ ⟨i,rfl⟩
  apply fieldOf_le ha
  apply Parameters.algebraic_of_finite (hf.image fun b ↦ code b i)
  intro σ hσ
  exact ⟨_,hs σ hσ a hx,congrFun (code_twist σ a) i⟩

theorem FixedFamily.algebraic_size (hs : FixedFamily k B S)
    (ha : B ⊆ fieldOf k ∅) (hc : Constructible S) :
    {a ∈ S | count k a = 0}.encard = S.encard := by
  rcases S.finite_or_infinite with hf|hi
  · rw [Set.sep_eq_self_iff_mem_true.mpr (fun _ hx ↦ hs.algebraic_of_finite ha hf hx)]
  obtain ⟨e⟩ := hs.zero_equiv ha hc hi
  rw [Set.encard_eq_top_iff.mpr hi,Set.encard_eq_top_iff]
  exact Set.infinite_coe_iff.mp (e.infinite_iff.mpr inferInstance)

/-- Both directions at one algebraic vertex use the same finite
collection of algebraic parameters. -/
theorem fixed_neighbours {a : Classes H} (ha : count k a = 0) :
    ∃ B : Set ℂ, B.Finite ∧ B ⊆ fieldOf k ∅ ∧
      FixedFamily k B {b | Arrow b a} ∧ FixedFamily k B {b | Arrow a b} := by
  obtain ⟨B,hb,hc,he⟩ := parameters_for_tuple (fun _ : Unit ↦ a) (fun _ ↦ ha)
  refine ⟨B,hb,hc,?_,?_⟩
  · intro σ hσ b h
    have h' := (twist_arrow σ b a).mpr h
    rwa [he σ hσ ()] at h'
  intro σ hσ b h
  have h' := (twist_arrow σ a b).mpr h
  rwa [he σ hσ ()] at h'

theorem algebraic_valencies {a : Classes H} (ha : count k a = 0) :
    {b | Arrow b a ∧ count k b = 0}.encard = {b | Arrow b a}.encard ∧
    {b | Arrow a b ∧ count k b = 0}.encard = {b | Arrow a b}.encard := by
  obtain ⟨B,_,hc,hs,ht⟩ := fixed_neighbours ha
  exact ⟨hs.algebraic_size hc (constructible_sources a),
    ht.algebraic_size hc (constructible_targets a)⟩

theorem algebraic_sources_over {a : Classes H} (ha : count k a = 0) [Infinite (Sources a)] :
    Nonempty ({b // Arrow b a ∧ count k b = 0} ≃ k) := by
  obtain ⟨B,_,hc,hs,_⟩ := fixed_neighbours ha
  exact hs.zero_equiv hc (constructible_sources a)
    (Set.infinite_coe_iff.mp (inferInstanceAs (Infinite (Sources a))))

theorem algebraic_targets_over {a : Classes H} (ha : count k a = 0) [Infinite (Targets a)] :
    Nonempty ({b // Arrow a b ∧ count k b = 0} ≃ k) := by
  obtain ⟨B,_,hc,_,ht⟩ := fixed_neighbours ha
  exact ht.zero_equiv hc (constructible_targets a)
    (Set.infinite_coe_iff.mp (inferInstanceAs (Infinite (Targets a))))

variable [Countable k]

theorem algebraic_sources {a : Classes H} (ha : count k a = 0) [Infinite (Sources a)] :
    Nonempty ({b // Arrow b a ∧ count k b = 0} ≃ ℕ) := by
  obtain ⟨e⟩ := algebraic_sources_over ha
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

theorem algebraic_targets {a : Classes H} (ha : count k a = 0) [Infinite (Targets a)] :
    Nonempty ({b // Arrow a b ∧ count k b = 0} ≃ ℕ) := by
  obtain ⟨e⟩ := algebraic_targets_over ha
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

end FiniteHilbert.Parameters
