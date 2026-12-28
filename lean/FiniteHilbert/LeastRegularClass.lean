import FiniteHilbert.GreatestOneRoot
import FiniteHilbert.ColumnNeighbor

/-! Identify the least regular pencil class in every size at least two. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision Deformation
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

def leastRegular (hn : 2 ≤ n) : Classes [1,n,2] :=
  oneNode ⟨nearColumn hn,near_ne hn⟩

theorem leastRegular_rep (hn : 2 ≤ n) : Represents (atLabel 0 (nearColumn hn)) (leastRegular hn) :=
  one_rep ⟨nearColumn hn,near_ne hn⟩

theorem least_regular (hn : 2 ≤ n) :
    IsLeast (SingularPencil.locus n)ᶜ (leastRegular hn) := by
  refine ⟨(leastRegular_rep hn).regular,fun x hx ↦ ?_⟩
  obtain ⟨p,⟨hp,_⟩,_⟩ := greatest_one_root hx
  exact le_trans ((one_order p ⟨nearColumn hn,near_ne hn⟩).mpr
    ((partition_le _ _).mp (near_le p.property hn))) hp

theorem regular_upper (hn : 2 ≤ n) : (SingularPencil.locus n)ᶜ = Set.Ici (leastRegular hn) := by
  ext x
  exact ⟨fun h ↦ (least_regular hn).2 h,fun h hs ↦
    (least_regular hn).1 (SingularPencil.lower n h hs)⟩

end FiniteHilbert.Segre.Kronecker
