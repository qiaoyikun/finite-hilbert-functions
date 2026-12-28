import FiniteHilbert.SignedFibers

/-!
# The quartic order and Hasse diagram are both quotients by the sign involution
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

theorem branch_iff {t : Option ℂ} :
    forgetParameter t = some TerminalQuartic.special ↔ t = some 1 ∨ t = some (-1) := by
  simpa [show forgetParameter (some 1) = some TerminalQuartic.special by simp [forgetParameter]]
    using (forget_eq (s := t) (r := some 1))

theorem forget_le : forget w ≤ forget v ↔ w ≤ v ∨ w ≤ v.reverse := by
  cases v <;> cases w <;>
    simp [TerminalQuartic.le_def,TerminalQuartic.Below,forget,below_iff,Below,Vertex.reverse,
      branch_iff,forget_eq,Option.map_eq_some_iff,neg_eq_iff_eq_neg]
  exact or_comm

theorem forget_level (v : Vertex) : TerminalQuartic.level (forget v) = level v := by
  cases v <;> rfl

theorem reverse_level (v : Vertex) : level v.reverse = level v := by
  cases v <;> rfl

theorem edge_le {v w : TerminalQuartic.Vertex} :
    TerminalQuartic.edge v w ↔
      w ≤ v ∧ TerminalQuartic.level w+1 = TerminalQuartic.level v := by
  rw [TerminalQuartic.edge_iff]
  exact ⟨fun ⟨h,e⟩ ↦ ⟨h.le,e⟩,fun ⟨h,e⟩ ↦
    ⟨lt_of_le_of_ne h (fun h ↦ by rw [h] at e; omega),e⟩⟩

theorem forget_edge :
    TerminalQuartic.edge (forget v) (forget w) ↔ edge v w ∨ edge v.reverse w := by
  rw [edge_le,forget_le,forget_level,forget_level,or_and_right]
  simp only [edge,reverse_level]

theorem project_le {Y : Classes H} : project Y ≤ project X ↔ Y ≤ X ∨ Y ≤ involution X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  obtain ⟨w,rfl⟩ := diagram.surjective Y
  simp [project_diagram,forget_le]

theorem project_arrow {Y : Classes H} :
    Arrow (project X) (project Y) ↔ Arrow X Y ∨ Arrow (involution X) Y := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  obtain ⟨w,rfl⟩ := diagram.surjective Y
  simp only [project_diagram,involution_diagram,arrow_iff,TerminalQuartic.arrow_iff,forget_edge]

end FiniteHilbert.BinaryPencil
