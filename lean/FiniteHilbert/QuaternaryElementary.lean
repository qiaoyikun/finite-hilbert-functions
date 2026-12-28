import FiniteHilbert.QuaternaryTables
import FiniteHilbert.QuaternarySamples

/-! The classes admitting models over any coefficient ring form an elementary lower set. -/
open HilbertModality FiniteHilbert.Descent
open FiniteHilbert.BinaryForms (subdiagram)
namespace FiniteHilbert.Segre.Four

variable {H : HF} (P : Panel H) {S : Set (Classes H)}

theorem Panel.lower_of_fixed (hs : P.fixedSet ⊆ S) : IsLowerSet S := by
  intro x y hy hx
  obtain ⟨v,rfl⟩ := P.labels.surjective y
  cases v with
  | core i => exact hs ⟨i,rfl⟩
  | moving t =>
    have hm := ((P.typical _).mpr ⟨t,rfl⟩).1 hy
    exact le_antisymm hy hm ▸ hx

theorem Panel.elementary_lower :
    (subdiagram S).IsElementary ↔ S.Infinite ∧ IsLowerSet S ∧ P.labels (.core 0) ∈ S := by
  rw [P.elementary_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨P.lower_of_fixed h,h ⟨0,rfl⟩⟩,?_⟩
  rintro ⟨hl,h⟩ y hy
  rw [← P.root_ideal] at hy
  exact hl hy h

variable (K : Type) [CommRing K] [Algebra K ℂ]

theorem Panel.models (h : ∀ l : Label, HasForm K (P.labels l.vertex)) :
    (subdiagram {a : Classes H | HasForm K a}).IsElementary ∧
      IsLowerSet {a : Classes H | HasForm K a} := by
  have hs : P.fixedSet ⊆ {a | HasForm K a} := by
    rintro x ⟨i,rfl⟩
    exact h (.core i)
  refine ⟨P.elementary_iff.mpr ⟨?_,hs⟩,P.lower_of_fixed hs⟩
  apply (Set.infinite_range_of_injective
    (P.labels.injective.comp (Label.injective.comp Sample.numbered_injective))).mono
  rintro _ ⟨i,rfl⟩
  exact h _

theorem output_models :
    (subdiagram {a : Classes [1,4,2] | HasForm K a}).IsElementary ∧
      IsLowerSet {a : Classes [1,4,2] | HasForm K a} :=
  outputPanel.models K fun l ↦ l.integral.1.extend K

theorem relation_models :
    (subdiagram {a : Classes [1,4,8] | HasForm K a}).IsElementary ∧
      IsLowerSet {a : Classes [1,4,8] | HasForm K a} :=
  relationPanel.models K fun l ↦ l.integral.2.extend K

end FiniteHilbert.Segre.Four
