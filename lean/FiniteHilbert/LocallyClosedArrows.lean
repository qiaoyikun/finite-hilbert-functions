import FiniteHilbert.LocallyClosedRanks
import Mathlib.Order.Interval.Set.OrdConnected

/-! Hasse arrows of a locally closed subspace are ambient arrows. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

theorem locallyClosed_convex {D : HF} {S : Set (Classes D)} (h : IsLocallyClosed S) :
    S.OrdConnected := by
  obtain ⟨U,V,hu,hv,rfl⟩ := h
  constructor
  intro x hx y hy z hz
  exact ⟨((Moduli.specializes_iff z x).mpr hz.1).mem_open hu hx.1,
    ((Moduli.specializes_iff y z).mpr hz.2).mem_closed hv hy.2⟩

theorem locallyClosed_arrow {D : HF} {S : Set (Classes D)} (h : IsLocallyClosed S)
    (x y : S) : Arrow x.val y.val ↔ Arrow x y := by
  apply Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ S))
  change (Set.range (Subtype.val : S → Classes D)).OrdConnected
  rw [Subtype.range_val]
  exact locallyClosed_convex h

end FiniteHilbert.Moduli

namespace FiniteHilbert.Segre.Kronecker

variable {n b m : ℕ}

theorem stratum_arrow (x y : rankStratum n b m) : Arrow x.val y.val ↔ Arrow x y :=
  Moduli.locallyClosed_arrow (rank_locallyClosed n 2 b m) x y

end FiniteHilbert.Segre.Kronecker
