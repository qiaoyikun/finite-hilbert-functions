import FiniteHilbert.RegularCommandResult

/-! Faithfully encode the computed vertex names as nested lists of natural numbers. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
variable {c : RegCommand}

abbrev WrittenKey := List (List ℕ)

def RegKey.write : RegKey → WrittenKey
  | .simple => []
  | .one l => [l]
  | .duo l k => [l,k]

theorem RegKey.write_injective : Function.Injective RegKey.write := by
  intro z w
  cases z <;> cases w <;> simp [write]

def RegCommand.rows (c : RegCommand) : List (WrittenKey × List WrittenKey) :=
  (regularRows c.size c.keys).map fun t ↦ (t.1.write,t.2.map RegKey.write)

def RegCommand.vertices (c : RegCommand) := c.rows.map Prod.fst

def RegCommand.edges (c : RegCommand) := c.rows.flatMap fun t ↦ t.2.map (Prod.mk t.1)

theorem RegCommand.vertices_eq (c : RegCommand) :
    c.vertices = c.keys.map RegKey.write := by
  simp [vertices,rows,regularRows,Function.comp_def]

theorem RegCommand.edges_eq (c : RegCommand) :
    c.edges = (keyArrows c.size c.keys).map (Prod.map RegKey.write RegKey.write) := by
  simp only [edges,rows,keyArrows,List.flatMap_map,List.map_flatMap,List.map_map]
  rfl

end FiniteHilbert.Segre.Collision
