import FiniteHilbert.FixedFiberOrder
import FiniteHilbert.EssentialLocalQueries

/-! Minimize one changed entry, with every other coordinate held fixed. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open Segre.LocalTest
variable {D : Projection n 2} {S : Finset ℂ} {mode : ℂ → Bool}
  {X : Σ _ : ℂ, ℕ}

def Jump (U V : Fiber D) (mode : ℂ → Bool) (S : Finset ℂ) (X : Σ _ : ℂ, ℕ) : Prop :=
  value U mode X < value V mode X ∧
    ∀ Y ∈ queries D S, Y ≠ X → value U mode Y = value V mode Y

theorem exists_jump (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    (hx : X ∈ queries D S) : ∃ U V : Fiber D, Jump U V mode S X := by
  obtain ⟨U,V,_,he⟩ := sharp_entry hn g hd mode hs hx
  rcases lt_or_gt_of_ne (mt (he X hx).mp (not_not.mpr rfl)) with h|h
  · exact ⟨U,V,h,fun Y hy hn' ↦ (he Y hy).mpr hn'⟩
  exact ⟨V,U,h,fun Y hy hn' ↦ ((he Y hy).mpr hn').symm⟩

theorem Jump.minimal {U V : Fiber D} (h : Jump U V mode S X) :
    ∃ W : Fiber D, Jump U W mode S X ∧
      ∀ Z : Fiber D, Jump U Z mode S X → value W mode X ≤ value Z mode X := by
  classical
  have he : ∃ j, ∃ Z : Fiber D, Jump U Z mode S X ∧ value Z mode X = j :=
    ⟨_,V,h,rfl⟩
  obtain ⟨W,hw,hm⟩ := Nat.find_spec he
  refine ⟨W,hw,fun Z hz ↦ ?_⟩
  rw [hm]
  exact Nat.find_min' he ⟨Z,hz,rfl⟩

end FiniteHilbert.SymSq.Fixed
