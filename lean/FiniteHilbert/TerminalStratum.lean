import FiniteHilbert.TerminalBoundary

/-!
# The unique orbit dimension attaining positive terminal modality
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem maximal_fiber (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H}
    (hx : count k x = r * lastSize H + 1 - embDim H ^ 2) :
    fiberDimension x = embDim H ^ 2 - 1 := by
  apply (h.projective_bound x).antisymm
  by_contra! he
  have := h.strict_saving hp k x he
  omega

theorem unique_stratum (hp : embDim H ^ 2 ≤ r * lastSize H) (j : ℕ) :
    natDim (j + (r * lastSize H + 1 - embDim H ^ 2)) ≤ lawDim (Xstratum H j) ↔
      j = (embDim H ^ 2 - 1) + offset H := by
  letI := prime_countable
  have hu (i : ℕ) (hi : natDim (i + (r * lastSize H + 1 - embDim H ^ 2)) ≤
      lawDim (Xstratum H i)) : i = (embDim H ^ 2 - 1) + offset H := by
    obtain ⟨x,hx,he⟩ := (stratum_spectrum ⊥ H i _).mp hi
    change orbitDimension x = i at hx
    rw [← hx,orbit_shift,h.maximal_fiber hp ⊥ he]
  refine ⟨hu j,fun hj ↦ ?_⟩
  obtain ⟨i,_,hi⟩ := h.deficit
  rwa [hj,← hu i hi]

theorem smaller_finite (hp : r * lastSize H = embDim H ^ 2) :
    ((topLevel H)ᶜ).Finite := by
  by_contra hi
  obtain ⟨j,hj⟩ := Moduli.infinite_stratum hi
  have hs := Moduli.positive_excess (hj.mono Set.inter_subset_right)
    (Set.Subset.rfl : Moduli.stratum H j ⊆ Moduli.stratum H j)
  rw [Moduli.laws_stratum] at hs
  have he : r * lastSize H + 1 - embDim H ^ 2 = 1 := by omega
  rw [← he,(h.unique_stratum hp.ge j)] at hs
  obtain ⟨x,hx,hl⟩ := hj.nonempty
  change orbitDimension x = j at hl
  rw [orbit_shift,hs] at hl
  have hf := (h.below_projective hx)
  omega

end FiniteHilbert.Terminal.Shape
