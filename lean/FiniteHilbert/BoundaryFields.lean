import FiniteHilbert.Descent
import FiniteHilbert.DefinitionFields
import FiniteHilbert.InfiniteDiagrams

/-!
# A common field of definition for every strict specialization

A finite boundary may be defined over one finitely generated extension.
The set of sources can still have cardinality continuum after excluding
all classes descending to that extension.
-/

open HilbertModality
namespace FiniteHilbert.Descent

variable {H : HF}

theorem common_boundary (H : HF) [Infinite (Classes H)] (k : Subfield ℂ) [Countable k] :
    ∃ (t : Set ℂ) (K : Subfield ℂ) (j : ℕ) (S U : Set (Classes H)) (b : Classes H),
      t.Finite ∧ K = Subfield.closure (↑k ∪ t) ∧ k ≤ K ∧ Countable K ∧
      Nonempty (S ≃ ℂ) ∧ S ⊆ Moduli.stratum H j ∧ IsAntichain (· ≤ ·) S ∧
      U.Finite ∧ b ∈ U ∧ (∀ x ∈ U, HasForm K x) ∧
      ∀ a ∈ S, ¬ HasForm K a ∧ Set.Iio a = U ∧ Arrow a b := by
  obtain ⟨j,S,U,b,he,hd,ha,hf,hb,h⟩ := Moduli.common_boundary H
  obtain ⟨t,K,ht,hK,hk,hc,hu⟩ := common_field hf k
  letI := hc
  let V := {a ∈ S | ¬ HasForm K a}
  have hv : V ⊆ S := fun _ h ↦ h.1
  exact ⟨t,K,j,V,U,b,ht,hK,hk,hc,avoid_forms K he,hv.trans hd,ha.subset hv,hf,hb,
    hu,fun a h' ↦ ⟨h'.2,h a h'.1⟩⟩

end FiniteHilbert.Descent
