import FiniteHilbert.CubicPencilReport

/-!
# The other sign, the quartic and all sources of a label
-/
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil


open Moduli Calculator
open scoped ENat

namespace Label

def flip : Label → Label
  | .plus => .minus
  | .minus => .plus
  | .regular t => .regular (t.map Neg.neg)
  | l => l

def quartic : Label → TerminalQuartic.Label
  | .pure => .pure
  | .triple => .triple
  | .plus | .minus => .double
  | .regular none => .regular (some 0)
  | .regular (some t) =>
    if t = 0 then .regular none else .regular (some ((-27/64)/t^2))

def sources : Label → Option (List Label)
  | .pure => some [.triple,.plus,.minus]
  | .triple => none
  | .plus => some [.regular (some 1)]
  | .minus => some [.regular (some (-1))]
  | .regular _ => some []

theorem sources_length (l : Label) : l.sources.map List.length = l.incoming := by
  cases l <;> rfl

theorem sources_correct (l : Label) (X : Classes H) :
    Arrow X (diagram l.vertex) ↔
      match l.sources with
      | none => ∃ t, X = diagram (.regular t)
      | some M => ∃ m ∈ M, X = diagram m.vertex := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  cases l <;> cases v <;> simp [covers,sources,vertex]

theorem flip_correct (l : Label) : involution (diagram l.vertex) = diagram l.flip.vertex := by
  rw [involution_diagram]
  rcases l with _|_|_|_|(_|t) <;> simp [flip,vertex,Vertex.reverse]

theorem quartic_vertex (l : Label) : l.quartic.vertex = forget l.vertex := by
  rcases l with _|_|_|_|(_|t) <;>
    simp [vertex,quartic,TerminalQuartic.Label.vertex,forget,forgetParameter]
  by_cases ht : t = 0
  · simp [ht]
  simp [ht,TerminalQuartic.special]

theorem quartic_correct (l : Label) :
    project (diagram l.vertex) = TerminalQuartic.diagram l.quartic.vertex := by
  rw [project_diagram,quartic_vertex]

end Label

theorem Input.quartic_correct {x : Input} {l : Label} (h : x.classify = some l) :
    x.quartic.classify = some l.quartic := by
  have hu := project_has ((rows_iff (diagram l.vertex).out.property).mp (classify_iff.mp h))
  rw [Label.quartic_correct] at hu
  rw [TerminalQuartic.Input.classify_iff,cast_quartic]
  exact hu

end FiniteHilbert.BinaryPencil
