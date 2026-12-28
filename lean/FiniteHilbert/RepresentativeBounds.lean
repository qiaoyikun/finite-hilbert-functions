import FiniteHilbert.ParameterTables
import FiniteHilbert.FiniteCoefficients
import FiniteHilbert.IndependentTuples

/-!
# The least number of parameters for representative tables

The lower bound allows arbitrary complex coefficients, repeated
parametrizations of the same class, and even extraneous outputs.
Only finiteness of each fibre and coverage of the classes matter.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {H : HF} {m : ℕ} {k : Subfield ℂ}

theorem Stable.finite_values {R : Fibers.Relation ι κ} (h : Stable k ∅ (Fibers.graph R))
    {u : ι → ℂ} (hf : (R u).Finite) {x : κ → ℂ} (hx : x ∈ R u) :
    Set.range x ⊆ fieldOf k (Set.range u) := by
  rintro _ ⟨j,rfl⟩
  apply algebraic_of_finite (hf.image fun y ↦ y j)
  intro σ hσ
  have he : σ ∘ u = u := funext fun i ↦ hσ.2 _ (Set.mem_range_self i)
  have ht := Codes.conjugate_mem h (hσ.mono (Set.empty_subset _)) u x hx
  rw [he] at ht
  exact ⟨_,ht,rfl⟩

theorem modality_of_tables {R : Fibers.Relation (Fin m) (Tensor H)}
    (hr : ConstructibleSet (Fibers.graph R)) (hf : ∀ u, (R u).Finite)
    (hc : ∀ a : Classes H, ∃ u, ∃ x ∈ R u, Encodes x a) : ModalityAtMost H m := by
  obtain ⟨K,hK,h⟩ := countable_base hr
  intro hm
  obtain ⟨a,ha⟩ := (modality_iff K H (m+1)).mp hm
  obtain ⟨u,x,hx,he⟩ := hc a
  have hb := (count_le_table K (encodes_iff_tables.mp he)).trans
    ((trSize_le_of_subset K (Set.finite_range _) (h.finite_values (hf u) hx)).trans
      (tuple_rank_le K u))
  omega

theorem LinearParameters.tables_class (p : LinearParameters H m) (u : Fin m → ℂ)
    (a : Classes H) :
    (∃ x ∈ p.tables u, Encodes x a) ↔ p.project a = u := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp hx
    rw [he.unique (encodes_iff_tables.mpr h.1)]
    exact hb
  intro ha
  obtain ⟨x,hx⟩ := selected_nonempty a
  exact ⟨x,Set.mem_iUnion₂.mpr ⟨a,ha,hx⟩,encodes_iff_tables.mpr hx.1⟩

theorem modality_tables_iff (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∃ R : Fibers.Relation (Fin m) (Tensor H),
      ConstructibleSet (Fibers.graph R) ∧ (∀ u, (R u).Finite) ∧
      ∀ a : Classes H, ∃ u, ∃ x ∈ R u, Encodes x a := by
  constructor
  · intro h
    obtain ⟨p⟩ := (linearParameters_iff H m).mpr h
    exact ⟨p.tables,p.tables_defined.constructible,p.tables_finite,
      fun a ↦ ⟨p.project a,(p.tables_class _ a).mpr rfl⟩⟩
  rintro ⟨_,hr,hf,hc⟩
  exact modality_of_tables hr hf hc

end FiniteHilbert.Parameters
