import FiniteHilbert.PencilFixedOrder
import FiniteHilbert.IdealScores

/-! The order already distinguishes every vertex of the finite lower diagram. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

open Symmetry

set_option maxHeartbeats 2800000 in
theorem core_rigid : Rigid coreOrder.Vertex := by
  apply idealScore_rigid
  decide +kernel

theorem principal_rigid : Rigid (Set.Iic (discrete 0)) := by
  intro e x
  obtain ⟨i,rfl⟩ := principal.surjective x
  have hi := core_rigid ((principal.trans e).trans principal.symm) i
  simpa using congrArg principal hi

end FiniteHilbert.Segre.Four
