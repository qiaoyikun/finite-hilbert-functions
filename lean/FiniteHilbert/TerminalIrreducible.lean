import FiniteHilbert.FullFamilies
import FiniteHilbert.TerminalOrbitBound
import FiniteHilbert.TerminalPrime

/-!
# Irreducibility and the upper bound on the maximal orbit
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem irreducible_classes : IsIrreducible (Set.univ : Set (Classes H)) := by
  rw [Moduli.irreducible_iff_prime,laws_univ]
  exact h.prime

theorem has_classes : Nonempty (Classes H) := h.exists_space.map classOf

theorem maximum_le : maxFiber H ≤ min (r * lastSize H) (embDim H ^ 2 - 1) := by
  obtain ⟨a,ha⟩ := topLevel_nonempty h.has_classes
  exact (show fiberDimension a = _ from ha).symm.trans_le (h.min_bound a)

end FiniteHilbert.Terminal.Shape
