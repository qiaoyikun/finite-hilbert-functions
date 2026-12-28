import FiniteHilbert.PencilRankTables
import FiniteHilbert.PencilRankReport

/-! Return tables precisely for finite families, including the empty one. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b m r s z a k : ℕ} {x y : Classes [1,n,2]}

def RankReport.graph : RankReport → Option Table
  | .empty => some []
  | .finite w => some (rankTable w)
  | .continuum _ => none

theorem RankReport.graph_iff {D : HF} {C : Set (Classes D)} {q : RankReport}
    (h : RankReport.Spec C q) : q.graph.isSome ↔ C.Finite := by
  cases q with
  | empty =>
    change C = ∅ at h
    rw [h]
    exact iff_of_true rfl Set.finite_empty
  | finite w => exact iff_of_true rfl h.2.1
  | continuum t =>
    obtain ⟨e⟩ := h.1
    have hi : C.Infinite := Set.infinite_coe_iff.mp
      (Infinite.of_injective e.symm e.symm.injective)
    exact iff_of_false (by simp [RankReport.graph]) hi

theorem empty_listed {A : Type*} [PartialOrder A] [IsEmpty A] : Listed A [] := by
  let e : Fin 0 ≃o A := ⟨Equiv.equivOfIsEmpty _ _,fun {x _} ↦ Fin.elim0 x⟩
  exact listed_by (Listing.chain (fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0)) e rfl

end FiniteHilbert.Segre.Kronecker
