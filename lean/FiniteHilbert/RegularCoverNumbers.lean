import FiniteHilbert.SmallRegularDiagrams

/-! Count all regular covers for residual sizes zero through three. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision Compression
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

def regularEdges (r : ℕ) : ℕ := if r = 2 then 1 else if r = 3 then 5 else 0

theorem regular_edges_small (hr : r ≤ 3) :
    coverCount (RegularClasses r) = regularEdges r := by
  by_cases h : r < 2
  · haveI : IsEmpty (Edges (RegularClasses r)) :=
      ⟨fun e ↦ h.not_ge (regular_size e.val.1.property)⟩
    rw [coverCount,Nat.card_of_isEmpty]
    simp [regularEdges,show r ≠ 2 by omega,show r ≠ 3 by omega]
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · rw [← coverCount_congr regularBinary,chain_coverCount]
    decide
  rw [← coverCount_congr regularTernary,regularFive.covers]
  decide

end FiniteHilbert.Segre.Kronecker
