import FiniteHilbert.PlaneProbe

/-! The neighbouring classes in the full complex diagram. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

namespace Label

def nodeLabel := regular (some (-27/4))

def targets : Label → List Label
  | pure => []
  | double => [pure]
  | concurrent => [double]
  | triangle | tangent => [concurrent]
  | secant => [triangle,tangent]
  | cusp => [tangent]
  | regular t => if t = some (-27/4) then [cusp,secant] else [cusp]

/-- The only infinite list of predecessors is the whole regular pencil. -/
def sources : Label → Option (List Label)
  | pure => some [double]
  | double => some [concurrent]
  | concurrent => some [triangle,tangent]
  | triangle => some [secant]
  | tangent => some [secant,cusp]
  | secant => some [nodeLabel]
  | cusp => none
  | regular _ => some []

def incoming (l : Label) := l.sources.map List.length

def presentation : Label → ℕ
  | pure => 2
  | double => 4
  | concurrent => 5
  | triangle | tangent => 6
  | secant | cusp => 7
  | regular _ => 8

def smooth : Label → Bool
  | regular t => decide (t ≠ some (-27/4))
  | _ => false

theorem vertex_node : nodeLabel.vertex = node := by
  norm_num [nodeLabel,vertex,node]

theorem node_iff (t : Option ℚ) :
    (regular t).vertex = node ↔ t = some (-27/4) := by
  rw [← vertex_node,injective.eq_iff,nodeLabel,Label.regular.injEq]

theorem rank_vertex (l : Label) : rank l.vertex = l.presentation := by cases l <;> rfl

theorem smooth_iff (l : Label) : l.smooth = true ↔ Smooth l.vertex.form := by
  rw [TernaryCubic.smooth_iff]
  cases l with
  | regular t =>
    have h := node_iff t
    rw [vertex,node,Vertex.regular.injEq] at h
    simp [smooth,vertex,nodal,h]
  | _ => simp [smooth,vertex]

variable (l : Label) (v : Vertex)

theorem target_iff : v ∈ l.targets.map vertex ↔ Edge l.vertex v := by
  rw [edge_list]
  cases l with
  | regular t =>
    rw [node_iff]
    by_cases h : t = some (-27/4) <;> simp [targets,h,vertex]
  | _ => simp [targets,vertex,node]

theorem source_iff :
    l.sources.elim (∃ t, v = .regular t) (fun s ↦ v ∈ s.map vertex) ↔ Edge v l.vertex := by
  rw [edge_list]
  cases l <;> simp [sources,vertex,nodeLabel,node,eq_comm]

theorem distinct_targets : l.targets.Nodup := by
  cases l <;> simp [targets]
  split <;> simp

theorem distinct_sources {ls : List Label} (h : l.sources = some ls) : ls.Nodup := by
  cases l <;> simp [sources] at h <;> subst ls <;> simp

end Label

end FiniteHilbert.TernaryCubic.Input
