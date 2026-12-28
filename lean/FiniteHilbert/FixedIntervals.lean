import FiniteHilbert.FixedRange
import FiniteHilbert.FixedRegularTarget
import FiniteHilbert.FixedDeterminantFiber

/-! Close the gap between intervals in a fiber and in the entire ordered pencil space. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open Segre.LocalTest
variable {D : Projection n 2} {S : Finset ℂ} {mode : ℂ → Bool}
  {X : Σ _ : ℂ, ℕ}

def Covers (A B : Projection n 2) : Prop :=
  Limit A B ∧ ¬ Limit B A ∧ ∀ C : Projection n 2,
    Limit A C → Limit C B → Limit C A ∨ Limit B C

theorem between {U V : Fiber D} (hu : Limit U.pencil A) (hv : Limit A V.pencil) :
    ∃ W : Fiber D, W.pencil = A := by
  have hn : 0 < n := by simpa [wellFormed] using (rep U.algebraClass).property.1
  have hg := regular_source V.regular (hv.inclusion n)
  have hs := hv.surjective (surj_of_orbit V.realized)
  let w : Locus [1,n,2] := ⟨law A,SymSq.mem hn (by decide) hs⟩
  have he : system A n = system D n :=
    (top_equal hg (hu.inclusion n)).trans U.line
  exact ⟨⟨A,hg,ofLaw w,law_in_orbit w,he⟩,rfl⟩

end FiniteHilbert.SymSq.Fixed
