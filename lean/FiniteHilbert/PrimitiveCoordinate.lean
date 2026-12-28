import FiniteHilbert.LinearParameters

/-!
# A primitive element for the field of moduli

The last coordinate is algebraic over the field of the projected
tuple. Adjoining this one coordinate gives the full field of moduli
over every base.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)
  (k : Subfield ℂ) (a : Classes H)

theorem project_respects : RespectsTwists k p.project :=
  linearCode_respects k H p.rows

theorem primitive :
    (IntermediateField.adjoin (valueField k p.project a) {p.lastValue a}).toSubfield =
      moduliField k a := by
  rw [← p.encode_moduli k a,valueField,valueField,p.encode_eq]
  have he : Set.range (Line.join (p.project a) (p.lastValue a)) =
      insert (p.lastValue a) (Set.range (p.project a)) := by
    simpa only [Set.empty_union] using
      range_join (B := ∅) (p.project a) (p.lastValue a)
  rw [he,← Set.singleton_union,Set.union_comm]
  exact congrArg IntermediateField.toSubfield
    (IntermediateField.adjoin_adjoin_left k (Set.range (p.project a)) {p.lastValue a})

theorem primitive_degree :
    let L := valueField k p.project a
    let E := IntermediateField.adjoin L {p.lastValue a}
    FiniteDimensional L E ∧ Module.finrank L E ≤ (p.fibre (p.project a)).ncard := by
  have hf : {b | p.project b = p.project a}.Finite := p.finite _
  obtain ⟨he,hd,hn⟩ := (p.project_respects k).degree hf
  have he' := IntermediateField.toSubfield_injective ((p.primitive k a).trans he.symm)
  dsimp only
  rw [he']
  exact ⟨hd,hn⟩

end FiniteHilbert.Parameters.LinearParameters
