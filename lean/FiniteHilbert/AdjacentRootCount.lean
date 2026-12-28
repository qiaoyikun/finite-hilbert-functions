import FiniteHilbert.SupportDrop
import Mathlib.Order.Cover

/-! Intermediate classes above a regular target and the allowed changes of support size. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

def RootStep (r s : ℕ) := (r = 2 ∧ s = 1) ∨ (2 < r ∧ s = 2)

theorem interval_record (hy : Represents M y) (h : y ≤ z) :
    ∃ R, Ranked R ∧ Represents R.flatten z := by
  obtain ⟨N,hN⟩ := (Segre.regular_iff z).mp
    (fun hz ↦ hy.regular (SingularPencil.lower n h hz))
  exact sorted_model hN

theorem support_strict (hx : Represents L x) (hy : Represents M y)
    (h : y ≤ x) (hc : (rootsOf M).card < (rootsOf L).card) : y < x :=
  lt_of_le_not_ge h (fun he ↦ hc.not_ge (support_le hy hx he))

theorem RootStep.interval (hs : RootStep (rootsOf L).card (rootsOf M).card)
    (hx : Represents L x) (hy : Represents M y) (hz : Represents N z)
    (h : y ≤ z) (k : z ≤ x) :
    (rootsOf N).card = (rootsOf L).card ∨ (rootsOf N).card = (rootsOf M).card := by
  have h₁ := support_le hz hy h
  have h₂ := support_le hx hz k
  rcases h₂.eq_or_lt with he | he
  · exact .inl he
  have := support_loss hx hz k he
  unfold RootStep at hs
  omega

end FiniteHilbert.Segre.Collision
