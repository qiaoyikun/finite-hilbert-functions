import FiniteHilbert.WordCoordinates

/-!
# Parameter spectrum of an ideal in any nonempty word chart

The upper endpoint adds the presentation-orbit dimension to the
intrinsic count. Both bounds and the ambient availability condition
are necessary and sufficient.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}

variable (k : Subfield ℂ)

theorem coordinates_relative (hw : (wordCoordinates a w).Nonempty) (n : ℕ) :
    n ≤ fiberDimension a ∧ Available k (count k a + n) ↔
      ∃ z ∈ wordCoordinates a w, rankAt k (Set.range (code a)) z = n := by
  have hs := (stable_coordinates k a w).truncated (Set.finite_range _)
    (constructible_fiber a _) n
  have he : affineDim (wordCoordinates a w) = natDim (fiberDimension a) := chart_fiber hw
  rwa [he,natDim_le_natDim,code_rank] at hs

theorem coordinates_over (hw : (wordCoordinates a w).Nonempty) (n : ℕ) :
    (∃ z ∈ wordCoordinates a w, trSize k (Set.range z) = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨?_,trSize_available k (Set.finite_range _)⟩
    rw [← add_coordinates k hz]
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
      ((coordinates_relative k hw _).mpr ⟨z,hz,rfl⟩).1 _⟩
  rintro ⟨⟨hl,hu⟩,ha⟩
  obtain ⟨z,hz,he⟩ := (coordinates_relative k hw (n - count k a)).mp
    ⟨by omega,by rwa [Nat.add_sub_of_le hl]⟩
  exact ⟨z,hz,by rw [← add_coordinates k hz,he,Nat.add_sub_of_le hl]⟩

theorem coordinate_spectrum [Countable k] (hw : (wordCoordinates a w).Nonempty) (n : ℕ) :
    (∃ z ∈ wordCoordinates a w, trSize k (Set.range z) = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) := by
  rw [coordinates_over k hw,and_iff_left (available_countable k _)]

end FiniteHilbert.Presentation
