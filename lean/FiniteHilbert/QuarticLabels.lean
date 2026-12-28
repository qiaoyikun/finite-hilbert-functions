import FiniteHilbert.QuarticFields

/-! Labels of the quartic classes admitting rational representatives. -/

namespace FiniteHilbert.TerminalQuartic

inductive Label
  | pure
  | triple
  | double
  | regular (t : Option ℚ)
  deriving DecidableEq, Repr

noncomputable def Label.vertex : Label → Vertex
  | .pure => .pure
  | .triple => .triple
  | .double => .double
  | .regular t => .regular (t.map Rat.cast)

end FiniteHilbert.TerminalQuartic
