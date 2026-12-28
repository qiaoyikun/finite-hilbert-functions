import FiniteHilbert.PlaneOrbitRanks

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {u v w : Vertex}

def Edge (u v : Vertex) : Prop :=
  level v + 1 = level u ∧ (v.key = none ∨ v.key = u.key)

theorem edge_list :
    Edge u v ↔
    (v = .pure ∧ u = .double) ∨
    (v = .double ∧ u = .concurrent) ∨
    (v = .concurrent ∧ (u = .triangle ∨ u = .tangent)) ∨
    (v = .triangle ∧ u = .secant) ∨
    (v = .tangent ∧ (u = .secant ∨ u = .cusp)) ∨
    (v = .cusp ∧ ∃ t, u = .regular t) ∨
    (v = .secant ∧ u = node) := by
  cases u <;> cases v <;> simp [Edge,level,key,node,nodal,eq_comm]

theorem Edge.move (h : Edge u v) : algebra v ≤ algebra u := by
  rcases edge_list.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,t,rfl⟩ | ⟨rfl,rfl⟩
  · exact pure_le_double
  · exact double_le_concurrent
  · exact concurrent_le_triangle
  · exact concurrent_le_tangent
  · exact triangle_le_secant
  · exact tangent_le_secant
  · exact tangent_le_cusp
  · exact cusp_le_regular t
  exact secant_le_node

theorem interpolate (h : level v + 1 < level u) :
    ∃ w : Vertex, level w = level v + 1 ∧ w.key = v.key := by
  have hu : level u ≤ 5 := by cases u <;> simp [level]
  have hv : level v < 4 := by omega
  cases v with
  | pure => exact ⟨.double,rfl,rfl⟩
  | double => exact ⟨.concurrent,rfl,rfl⟩
  | concurrent => exact ⟨.tangent,rfl,rfl⟩
  | triangle => exact ⟨.secant,rfl,rfl⟩
  | tangent => exact ⟨.cusp,rfl,rfl⟩
  | _ => simp [level] at hv

theorem reach {u v : Vertex} (h : level v < level u) (hk : v.key = none ∨ v.key = u.key) :
    algebra v ≤ algebra u := by
  by_cases he : level v+1 = level u
  · exact Edge.move ⟨he,hk⟩
  obtain ⟨w,hw,hk'⟩ := interpolate (show level v + 1 < level u by omega)
  exact (Edge.move (u := w) (v := v) ⟨hw.symm,.inr hk'.symm⟩).trans
    (reach (v := w) (by omega) (by rwa [hk']))
termination_by level u - level v
decreasing_by omega

end FiniteHilbert.TernaryCubic
