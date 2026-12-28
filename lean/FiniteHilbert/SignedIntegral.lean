import FiniteHilbert.SignedMonic
import FiniteHilbert.Descent

/-!
# All and only the rational labels have integral models
-/
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open IntegralTable

theorem Label.correct (l : Label) : l.table.Represents (diagram l.vertex) := by
  have he : diagram l.vertex = ofLaw (H := H) ⟨law l.monic,mem _⟩ := by
    obtain ⟨x,y,hxy⟩ := l.monic_has.presented l.monic_a
    exact (eq_ofLaw_iff _ _).mpr ((isomorphic_iff_lawOrbit (rep_models (diagram l.vertex))
      (hxy.models (diagram l.vertex).out.property)).mp ⟨AlgEquiv.refl⟩)
  rw [he]
  apply number_represents _ _ B
  intro i j
  change law l.monic (B i) (B j) = _
  rw [law_basis]
  exact (eval_wordZ l.matches _ _).symm

theorem integral_iff (v : Vertex) :
    Descent.HasForm ℤ (diagram v) ↔ v.value ∈ (⊥ : Subfield ℂ) := by
  refine ⟨fun h ↦ (hasForm_iff _ v).mp (h.extend (⊥ : Subfield ℂ)),fun hv ↦ ?_⟩
  obtain ⟨l,rfl⟩ := label_exists _ hv
  exact Descent.hasForm_of_sparse l.correct.sparse

theorem integral_labels (a : Classes H) :
    Descent.HasForm ℤ a ↔ ∃! l : Label, l.table.Represents a := by
  constructor
  · obtain ⟨v,rfl⟩ := diagram.surjective a
    intro h
    obtain ⟨l,rfl⟩ := label_exists v ((integral_iff _).mp h)
    exact ⟨l,l.correct,fun m hm ↦ Label.injective
      (diagram.injective (m.correct.unique hm))⟩
  rintro ⟨l,h,_⟩
  exact Descent.hasForm_of_sparse h.sparse

end FiniteHilbert.BinaryPencil
