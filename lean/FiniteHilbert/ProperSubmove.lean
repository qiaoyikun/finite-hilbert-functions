import FiniteHilbert.ProfileMove

/-! A strictly smaller nonempty interval gives a proper intermediate profile. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

theorem Move.submove (h : Move L M a q p) (g : Move L N a u v)
    (hl : q ≤ u) (hr : v ≤ p) : Dominates N M := by
  intro t j
  rw [h.formula,g.formula]
  by_cases he : a = t
  · simp only [he,eq_self_iff_true,true_and]
    split_ifs <;> omega
  simp [he]

theorem Move.proper (h : Move L M a q p) (g : Move L N a u v)
    (hs : q < u ∨ v < p) : ¬ Dominates M N := by
  intro hd
  have hg := h.gap
  rcases hs with h₁|h₂
  · have hu := h.interval.inside (q+1) (by omega) (by omega)
    have hv := hd a (q+1)
    rw [g.formula,if_neg (by omega),add_zero] at hv
    exact hv.not_gt hu
  have hu := h.interval.inside (p-1) (by omega) (by omega)
  have hv := hd a (p-1)
  rw [g.formula,if_neg (by omega),add_zero] at hv
  exact hv.not_gt hu

end FiniteHilbert.Segre.Deformation
