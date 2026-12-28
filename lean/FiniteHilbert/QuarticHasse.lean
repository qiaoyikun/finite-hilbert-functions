import FiniteHilbert.QuarticOrder
import FiniteHilbert.OrderCounts
import FiniteHilbert.Components

/-!
# Covers and endpoints of the terminal binary quartic diagram
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

open Vertex

theorem le_def (v w : Vertex) : v ≤ w ↔ Below v w := Iff.rfl

def level : Vertex → ℕ
  | .pure => 0
  | triple | double => 1
  | regular _ => 2

theorem level_strict : StrictMono level := by
  intro v w
  cases v <;> cases w <;> simp [lt_iff_le_and_ne,le_def,Below,level]

/-- Source first, as in the finite diagrams. -/
def edge : Vertex → Vertex → Prop
  | triple, .pure | double, .pure | regular _, triple => True
  | regular t, double => t = some special
  | _, _ => False

theorem edge_iff (v w : Vertex) :
    edge v w ↔ w < v ∧ level w + 1 = level v := by
  cases v <;> cases w <;> simp [edge,lt_iff_le_and_ne,le_def,Below,level]

theorem cover_iff (v w : Vertex) : w ⋖ v ↔ edge v w := by
  constructor
  · intro h
    have h₁ := h.lt
    cases v <;> cases w <;> simp [edge,lt_iff_le_and_ne,le_def,Below] at h₁ ⊢
    · exact h.2 (show Vertex.pure < triple by simp [lt_iff_le_and_ne,le_def,Below])
        (by simp [lt_iff_le_and_ne,le_def,Below])
    exact h₁
  intro h
  obtain ⟨hlt,he⟩ := (edge_iff v w).mp h
  refine ⟨hlt,fun u h₁ h₂ ↦ ?_⟩
  have h₃ := level_strict h₁
  have h₄ := level_strict h₂
  omega

theorem arrow_iff (v w : Vertex) : Arrow (diagram v) (diagram w) ↔ edge v w :=
  (apply_covBy_apply_iff diagram).trans (cover_iff v w)

theorem closed_iff (a : Classes H) : ClosedOrbit a ↔ a = diagram Vertex.pure := by
  rw [closedOrbit_iff]
  refine ⟨fun h ↦ le_antisymm (h (bottom a)) (bottom a),?_⟩
  rintro rfl b _
  exact bottom b

theorem maximal_iff (v : Vertex) : IsMax (diagram v) ↔ ∃ t, v = regular t := by
  constructor
  · intro hm
    cases v with
    | pure => exact (hm.not_lt (diagram.strictMono (show Vertex.pure < triple by
        simp [lt_iff_le_and_ne,le_def,Below]))).elim
    | triple => exact (hm.not_lt (diagram.strictMono (show triple < regular none by
        simp [lt_iff_le_and_ne,le_def,Below]))).elim
    | double => exact (hm.not_lt (diagram.strictMono (show double < regular (some special) by
        simp [lt_iff_le_and_ne,le_def,Below]))).elim
    | regular t => exact ⟨t,rfl⟩
  rintro ⟨t,rfl⟩ a h
  obtain ⟨w,rfl⟩ := diagram.surjective a
  simp [le_def,Below] at h
  exact le_of_eq (congrArg diagram h.symm)

end FiniteHilbert.TerminalQuartic
