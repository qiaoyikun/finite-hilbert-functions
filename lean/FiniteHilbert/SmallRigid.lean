import FiniteHilbert.OrderScores
import FiniteHilbert.LayerSymmetry

/-!
# The rigid fixed tables and all F10 orders
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open Fixed

theorem rigid_terminal : Rigid terminal.Vertex := by
  apply score_rigid
  decide +kernel

theorem rigid_layers (m : ℕ) : Rigid (Ternary.layers m).V :=
  rigid_layers_of_terminal rigid_terminal m

theorem rigid_pencil : Rigid pencils.Vertex := by
  apply score_rigid
  decide +kernel

theorem rigid_nine : Rigid f9tail.Vertex := by
  apply score_rigid
  decide +kernel

theorem rigid_eight : Rigid f8_3.Vertex := by
  apply score_rigid
  decide +kernel

end FiniteHilbert.Symmetry
