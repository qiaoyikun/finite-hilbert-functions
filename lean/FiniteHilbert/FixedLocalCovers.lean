import FiniteHilbert.FixedLocalJump
import FiniteHilbert.FixedIntervals
import FiniteHilbert.FixedStrictClasses

/-! Each indispensable query is witnessed on a cover among all ordered systems. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open Segre.LocalTest
variable {D : Projection n 2} {S : Finset ℂ} {mode : ℂ → Bool}
  {X : Σ _ : ℂ, ℕ}

variable {U V : Fiber D}

theorem Jump.limit (h : Jump U V mode S X)
    (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0) : Limit U.pencil V.pencil := by
  apply (fiber_iff U V mode hs).mpr
  intro Y hy
  by_cases he : Y = X
  · rw [he]; exact h.1.le
  exact (h.2 Y hy he).le

theorem Jump.cover (h : Jump U V mode S X)
    (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    (hx : X ∈ queries D S)
    (hm : ∀ W : Fiber D, Jump U W mode S X → value V mode X ≤ value W mode X) :
    Covers U.pencil V.pencil := by
  refine ⟨h.limit hs,fun e ↦ h.1.not_ge ((fiber_iff V U mode hs).mp e X hx),?_⟩
  intro C hc hc'
  obtain ⟨W,rfl⟩ := between hc hc'
  have hu := (fiber_iff U W mode hs).mp hc
  have hv := (fiber_iff W V mode hs).mp hc'
  have he (Y) (hy : Y ∈ queries D S) (hne : Y ≠ X) :
      value U mode Y = value W mode Y :=
    le_antisymm (hu Y hy) ((hv Y hy).trans (h.2 Y hy hne).ge)
  rcases (hu X hx).eq_or_lt with h₁|h₁
  · left
    apply (fiber_iff W U mode hs).mpr
    intro Y hy
    by_cases hn : Y = X
    · rw [hn]; exact h₁.ge
    exact (he Y hy hn).ge
  right
  apply (fiber_iff V W mode hs).mpr
  intro Y hy
  by_cases hn : Y = X
  · rw [hn]; exact hm W ⟨h₁,he⟩
  exact (h.2 Y hy hn).ge.trans (hu Y hy)

theorem query_cover (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    (hx : X ∈ queries D S) :
    ∃ U V : Fiber D, Jump U V mode S X ∧ Covers U.pencil V.pencil ∧
      V.algebraClass < U.algebraClass := by
  obtain ⟨U,V,h⟩ := exists_jump hn g hd mode hs hx
  obtain ⟨W,hw,hm⟩ := h.minimal
  have hc := hw.cover hs hx hm
  refine ⟨U,W,hw,hc,lt_of_le_of_ne (hc.1.le U.realized W.realized) ?_⟩
  exact fun he ↦ hc.2.1
    ((hc.1.reverse_iff U.regular W.regular U.realized W.realized).mpr he.symm)

end FiniteHilbert.SymSq.Fixed
