import FiniteHilbert.SparseLevels
import FiniteHilbert.DimensionBound

/-!
# The smallest presentation dimensions have only finitely many classes
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {b : ℕ}

theorem small_finite (H : HF) : ∀ j < embDim H, (levelSet H j).Finite := by
  intro j hj
  by_cases hf : H = [1] ∨ f1 H = true
  · have he : Nat.card (Classes H) = 1 := by
      rcases hf with rfl | h
      · exact field_card
      exact full_card_of_test h
    letI := Nat.finite_of_card_ne_zero (by rw [he]; decide : Nat.card (Classes H) ≠ 0)
    exact Set.toFinite _
  refine (Set.finite_coe_iff.mp (Monomial.closed_finite H)).subset ?_
  intro a ha
  show ClosedOrbit a
  by_contra hn
  exact hj.not_ge (((lower_bound a hf).2 hn).trans_eq (show fiberDimension a = j from ha))

theorem small_orbit_exact (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hb : familyDimension (Set.univ : Set (Classes H)) = natDim b)
    (hp : maxFiber H ≤ embDim H + 1) :
    ModalityExactly H (b - maxFiber H) :=
  sparse_exact hi hb (small_finite H) hp

end FiniteHilbert.Presentation
