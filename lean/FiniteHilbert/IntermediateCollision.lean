import FiniteHilbert.SingleRootTarget

/-! Any collapse from at least three labels to a single label has an intermediate two-label class. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem Ranked.intermediate (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y) (h : y ≤ x)
    (hb : 2 < (rootsOf rows.flatten).card) (hc : (rootsOf other.flatten).card = 1)
    (ha : a ∈ rootsOf rows.flatten) :
    ∃ z, Represents (joined rows (BinaryForms.exception a 0 1)) z ∧ y < z ∧ z < x := by
  obtain ⟨z,hz,h₁,he⟩ := hr.isolate hx ha (by omega)
  have h₂ : y ≤ z := by
    apply ((hr.merge _).single_iff hs hz hy hc).mpr
    rw [hr.merge_tails]
    exact hr.tails_mono hs hx hy h
  exact ⟨z,hz,support_strict hz hy h₂ (by omega),support_strict hx hz h₁ (by omega)⟩

theorem Ranked.root_step (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y) (h : y ⋖ x)
    (hc : (rootsOf other.flatten).card < (rootsOf rows.flatten).card) :
    RootStep (rootsOf rows.flatten).card (rootsOf other.flatten).card := by
  have hl := support_loss hx hy h.1.le hc
  have hp := Finset.card_pos.mpr (roots_nonempty hy)
  by_contra hn
  unfold RootStep at hn
  obtain ⟨a,ha⟩ := roots_nonempty hx
  obtain ⟨z,_,h₁,h₂⟩ := hr.intermediate hs hx hy h.1.le (by omega) (by omega) ha
  exact h.2 h₁ h₂

end FiniteHilbert.Segre.Collision
