import FiniteHilbert.PencilDuality
import FiniteHilbert.CubicPencilOutputs

/-!
# The unsigned quartic records a pencil up to complementary duality
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

theorem self_dual (v : Vertex) : pair.dual (diagram v) = diagram v ↔
    v = .pure ∨ v = .triple ∨ v = .regular none ∨ v = .regular (some 0) := by
  rw [dual_eq,fixed]

theorem dual_fibers {Y : Classes H} :
    project Y = project X ↔ Y = X ∨ Y = pair.dual X := by
  rw [dual_eq,project_fiber]

theorem quotient_order {Y : Classes H} :
    project Y ≤ project X ↔ Y ≤ X ∨ Y ≤ pair.dual X := by
  rw [dual_eq,project_le]

theorem quotient_arrows {Y : Classes H} :
    Arrow (project X) (project Y) ↔ Arrow X Y ∨ Arrow (pair.dual X) Y := by
  rw [dual_eq,project_arrow]

theorem Label.dual (l : Label) : pair.dual (diagram l.vertex) = diagram l.flip.vertex := by
  rw [dual_eq,l.flip_correct]

theorem Input.dual_answer {x : Input} {l : Label} (h : x.classify = some l) :
    ∃ a : Classes H, HasRows a.out.val x.r.cast x.s.cast ∧
      l.flip.table.Represents (pair.dual a) ∧
      project a = TerminalQuartic.diagram l.quartic.vertex := by
  refine ⟨diagram l.vertex,classify_iff.mp h,?_,l.quartic_correct⟩
  rw [l.dual]
  exact l.flip.correct

end FiniteHilbert.BinaryPencil
