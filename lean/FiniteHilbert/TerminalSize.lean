import FiniteHilbert.TerminalGraphDimension
import FiniteHilbert.FamilyMax

/-!
# Dimension of a full terminal Hilbert locus
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H}

theorem full_chart (u : Marks H) :
    chart H (Y H) u = Set.range (chartCoords (u := u)) := by
  ext z
  constructor
  · rintro ⟨I,hI,q,hq,hk,he⟩
    exact ⟨⟨⟨I,hI⟩,q,hq,hk⟩,funext fun i ↦ (he i.1 i.2).symm⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,b.point.mem,b.q,b.norm.1,b.norm.2,fun _ _ ↦ rfl⟩

include h

theorem ideal_dimension : idealDim H (Y H) = natDim (r * lastSize H) := by
  apply le_antisymm
  · refine iSup_le fun u ↦ ?_
    rw [full_chart]
    cases isEmpty_or_nonempty (Entry u) with
    | inl h₀ =>
      rw [Set.range_eq_empty,affineDim_empty]
      exact bot_le
    | inr h₁ =>
      obtain ⟨a⟩ := h₁
      exact (h.chart_dimension a).le
  obtain ⟨a⟩ := h.exists_space
  obtain ⟨u,q,hq⟩ := has_chart a
  apply le_iSup_of_le u
  rw [full_chart,h.chart_dimension (⟨a,q,hq⟩ : Entry u)]

theorem total_dimension :
    familyDimension (Set.univ : Set (Classes H)) = natDim (r * lastSize H) :=
  (familyDimension_univ _).trans h.ideal_dimension

theorem family_bound (S : Set (Classes H)) :
    familyDimension S ≤ natDim (r * lastSize H) := by
  rw [← h.ideal_dimension]
  apply idealDim_mono
  rintro _ ⟨a,_,rfl⟩
  exact a.mem

theorem orbit_bound (x : Classes H) : fiberDimension x ≤ r * lastSize H := by
  apply natDim_le_natDim.mp
  rw [← fiberDimension_spec,← h.ideal_dimension]
  apply idealDim_mono
  rintro _ ⟨a,_,rfl⟩
  exact a.mem

end FiniteHilbert.Terminal.Shape
