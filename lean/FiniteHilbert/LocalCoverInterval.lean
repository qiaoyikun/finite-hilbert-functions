import FiniteHilbert.ReplacePartition
import FiniteHilbert.BlockCoverRule

/-! Realizable local intervals of a fixed-label cover are trivial. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {K : Type*} {L M N : Blocks K} {a b t : K}

theorem monotone_size (hl : valid L) (h : Dominates L M) : size L ≤ size M := by
  apply totals_size_le hl
  intro t
  rw [← profile_total (Nat.le_add_right (size L) (size M)),
    ← profile_total (Nat.le_add_left (size M) (size L))]
  exact h t _

theorem local_interval (hc : ProfileCover L M) (hl : valid L) (hn : valid N)
    (he : size L = size M) (h₁ : profile L a ≤ profile N b)
    (h₂ : profile N b ≤ profile M a) :
    profile N b = profile L a ∨ profile N b = profile M a := by
  let R := replaceLabel L N a b
  have hv : valid R := replace_valid hl hn a b
  have hx : Dominates L R := by
    intro t j
    rw [replace_profile]
    split
    · subst t
      exact h₁ j
    exact le_rfl
  have hy : Dominates R M := by
    intro t j
    rw [replace_profile]
    split
    · subst t
      exact h₂ j
    exact hc.1 t j
  have hd : size R = size L :=
    le_antisymm ((monotone_size hv hy).trans he.ge) (monotone_size hl hx)
  rcases hc.2.2 R hv hd hx hy with h | h
  · left
    exact le_antisymm (fun j ↦ by simpa [R,replace_profile] using h a j) h₁
  right
  exact le_antisymm h₂ (fun j ↦ by simpa [R,replace_profile] using h a j)

end FiniteHilbert.Segre.Collision
