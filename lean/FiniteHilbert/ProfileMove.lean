import FiniteHilbert.TransferProfile

/-! A single strict transfer is visible as a unit increment on an open interval. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

structure Move (L M : Blocks K) (a : K) (q p : ℕ) : Prop where
  gap : q+2 ≤ p
  formula : ∀ t j, profile M t j = profile L t j + if a = t ∧ q < j ∧ j < p then 1 else 0

theorem Move.mono (h : Move L M a q p) : Dominates L M := by
  intro t j
  rw [h.formula]
  exact Nat.le_add_right _ _

theorem Move.interval (h : Move L M a q p) : StrictInterval L M a q p := by
  refine ⟨h.gap,?_,?_,fun j hj hp ↦ ?_⟩
  · simp [h.formula]
  · simp [h.formula]
  simp [h.formula,hj,hp]

theorem Move.strict (h : Move L M a q p) : ¬ Dominates M L := by
  intro g
  have hg := h.gap
  exact (g a (q+1)).not_gt (h.interval.inside _ (by omega) (by omega))

theorem move_of_pair (hp : q+2 ≤ p) (he : L.Perm (withPair a p q R)) :
    Move L (withPair a (p-1) (q+1) R) a q p := by
  refine ⟨hp,fun t j ↦ ?_⟩
  rw [profile_transfer (by omega : q < p)]
  exact congrArg (· + _) (he.symm.map _).sum_eq

end FiniteHilbert.Segre.Deformation
