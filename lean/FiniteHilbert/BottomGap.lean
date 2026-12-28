import FiniteHilbert.TightRanks
import FiniteHilbert.OrbitDimension
import Mathlib.Order.Atoms.Finite

/-! Propagating a known dimension gap at the closed orbit through a ranked order. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {P : Type} [PartialOrder P] {r f : P → ℕ}

def withGap (k gap level : ℕ) := k + level + if level = 0 then 0 else gap

theorem UnitSteps.squeeze_gap [Finite P] (hr : UnitSteps r) (hf : StrictMono f)
    {a b : P} (ha : IsBot a) (hb : IsTop b) (h₀ : r a = 0)
    {k gap : ℕ} (h₁ : f a = k) (h₂ : ∀ x, a ⋖ x → k+1+gap ≤ f x)
    (h₃ : f b ≤ k+r b+gap) (x : P) : f x = withGap k gap (r x) := by
  by_cases hx : a = x
  · subst x; simp [withGap,h₀,h₁]
  obtain ⟨y,hy,hyx⟩ := exists_covBy_le_of_lt (ha.lt_of_ne hx)
  have := hr.interval_bound hf hyx
  have := hr.interval_bound hf (hb x)
  have := h₂ y hy
  have := hr hy
  have := hr.mono (ha.lt_of_ne hx)
  unfold withGap
  split <;> omega

theorem gap_drop {H : HF} (e : P ≃o Classes H) (hr : UnitSteps r) {k gap : ℕ}
    (h : ∀ i, Presentation.fiberDimension (e i) = withGap k gap (r i))
    {x y : P} (hxy : y ⋖ x) :
    orbitDimension (e x) - orbitDimension (e y) = 1 + if r y = 0 then gap else 0 := by
  rw [Presentation.drop_eq,h,h,withGap,withGap]
  have := hr hxy
  split_ifs <;> omega

end FiniteHilbert
