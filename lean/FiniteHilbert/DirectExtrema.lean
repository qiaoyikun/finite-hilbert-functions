import FiniteHilbert.TerminalStratum

/-!
# Orbit extrema as a consequence of the exact modality

The total dimension forces the largest orbit. This proof uses no
choice of explicit diagonal test plane.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem direct_peak :
    maxFiber H = min (r * lastSize H) (embDim H ^ 2 - 1) := by
  have hb := defect_bound h.has_classes h.total_dimension
  have hl : r * lastSize H - maxFiber H ≤ r * lastSize H + 1 - embDim H ^ 2 :=
    le_of_not_gt fun he ↦ h.direct_formula.2 (modalityAtLeast_mono he hb)
  have hn := pow_pos h.letters_pos 2
  have := h.maximum_le
  omega

theorem direct_extrema :
    ∃ x : Classes H, let p := min (r * lastSize H) (embDim H ^ 2 - 1)
                    fiberDimension x = p ∧
                    orbitDimension x = p + (radicalDim H - embDim H) * radicalDim H ∧
                    derivations x = embDim H * radicalDim H - p ∧
                    ∀ y : Classes H, fiberDimension y ≤ p ∧
                      orbitDimension y ≤ orbitDimension x ∧ derivations x ≤ derivations y := by
  obtain ⟨x,hx⟩ := topLevel_nonempty h.has_classes
  change fiberDimension x = maxFiber H at hx
  rw [← h.direct_peak]
  have he (y : Classes H) : fiberDimension y + derivations y = embDim H * radicalDim H :=
    (class_dimensions y _ (lawOrbit_refl _)).2
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [orbit_shift,hx]
    rfl
  · have := he x
    omega
  intro y
  have := he x
  have := he y
  have := le_maxFiber y
  rw [orbit_shift,orbit_shift]
  omega

end FiniteHilbert.Terminal.Shape
