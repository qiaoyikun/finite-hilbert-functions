import FiniteHilbert.PencilDiagram

/-! Representatives of the vertices in the two diagrams of conic pencils. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

theorem relation_witness (i : Fin 8) :
    ∃ B : Projection 3 4, Function.Surjective B ∧ Relations B (shape i) ∧
      law B ∈ orbit (relationDiagram (Fixed.pencils.enum i)) := by
  obtain ⟨A,ha,hA,ho⟩ := output_witness i
  obtain ⟨B,hb,hk⟩ := perp_projection (r := 4) ha (by decide)
  obtain ⟨u,v,hf⟩ := forms_shape i
  let y : Locus [1,3,4] := ⟨law B,mem (by decide) (by decide) hb⟩
  have he := (dual_pair (Fixed.pencils.enum i)).unique
    (c := ofLaw y) ⟨A,B,ho,law_in_orbit y,hk⟩
  exact ⟨B,hb,hA.toRelations hk hf,(eq_ofLaw_iff _ y).mp he⟩

end FiniteHilbert.Pencils
