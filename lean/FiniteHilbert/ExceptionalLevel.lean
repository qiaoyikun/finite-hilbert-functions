import FiniteHilbert.FillLevels
import FiniteHilbert.TerminalElementary

/-! Recovering the finite lower levels of a modality-one diagram. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Diagrams
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} {S : Set (Classes H)} {m n : ℕ}
variable (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)

def exceptionalTop (H : HF) := topLevel H \ regular H

def smallLevels (H : HF) (n : ℕ) : Prop :=
  ∀ x ∉ topLevel H, {a : Classes H | orbitDimension a = orbitDimension x}.ncard ≤ n

theorem top_iff_law {x : Classes H} :
    x ∈ topLevel H ↔ orbitDimension x = maxFiber H + offset H := by
  rw [topLevel_eq]
  rfl

theorem same_level_lower {x : Classes H} (hx : x ∉ topLevel H) :
    {a : Classes H | orbitDimension a = orbitDimension x} ⊆ (topLevel H)ᶜ := by
  intro a ha he
  exact hx (top_iff_law.mpr ((show orbitDimension a = orbitDimension x from ha).symm.trans
    (top_iff_law.mp he)))

include h hp in
theorem smallLevels_of_count (hn : (topLevel H)ᶜ.ncard ≤ n) : smallLevels H n :=
  fun _ hx ↦ (Set.ncard_le_ncard (same_level_lower hx) (h.smaller_finite hp)).trans hn

include h hp in
theorem fill_lower (ht : Tests S n) (hs : smallLevels H n) : (topLevel H)ᶜ ⊆ S := by
  intro x hx
  exact ht.fill ((h.smaller_finite hp).subset (same_level_lower hx)) (hs x hx) rfl

include h hp in
theorem infinite_regular : (regular H).Infinite := by
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun he ↦ hp.not_lt (h.finite_iff.mp he)
  simpa using (h.finite_irregular hp).infinite_compl

include h hp in
theorem finite_exceptionalTop : (exceptionalTop H).Finite :=
  (h.finite_irregular hp).subset fun _ hx ↦ hx.2

theorem match_full {x y : Classes H} (hs : (topLevel H)ᶜ ⊆ S)
    (he : ∀ z ∈ S, z < x ↔ z < y) : Set.Iio x = Set.Iio y := by
  have h₀ {a b : Classes H} (hab : a < b) : a ∈ S :=
    hs (fun ha ↦ hab.not_ge (topLevel_maximal ha hab.le))
  exact Set.ext fun z ↦ ⟨fun hz ↦ (he z (h₀ hz)).mp hz,fun hz ↦ (he z (h₀ hz)).mpr hz⟩

theorem regular_cone {x y : Classes H} (hx : x ∈ regular H) (hy : y ∈ topLevel H) :
    y ∈ regular H ↔ Set.Iio y = Set.Iio x := by
  rw [regular_iff hx,top_iff_law.mp hy,top_iff_law.mp hx.2,and_iff_right rfl]

end FiniteHilbert.Terminal.Shape
