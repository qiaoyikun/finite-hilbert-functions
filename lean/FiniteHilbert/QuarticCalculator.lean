import FiniteHilbert.QuarticInput
import FiniteHilbert.QuarticDimensions
import FiniteHilbert.QuarticValencies

/-!
# A certified answer to a rational quartic query

The lists of outgoing arrows concern all complex classes. An absent
incoming count records a continuum of sources.
-/

open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Calculator
open scoped ENat
namespace FiniteHilbert.TerminalQuartic

namespace Label

def targets : Label → List Label
  | .pure => []
  | .triple | .double => [.pure]
  | .regular t => if t = some (-27/64) then [.triple,.double] else [.triple]

def incoming : Label → Option ℕ
  | .pure => some 2
  | .triple => none
  | .double => some 1
  | .regular _ => some 0

def presentation : Label → ℕ
  | .pure => 1
  | .triple | .double => 2
  | .regular _ => 3

def dimensions (l : Label) : Dimensions := dimensionData H l.presentation

theorem dimensions_correct (l : Label) :
    l.dimensions = dimensionsOf (diagram l.vertex) := by
  apply dimensionData_spec
  rw [TerminalQuartic.dimensions]
  cases l <;> rfl

theorem nodup (l : Label) : l.targets.Nodup := by
  cases l <;> simp [targets]
  split <;> simp

theorem cast_special (t : Option ℚ) :
    t.map Rat.cast = some special ↔ t = some (-27/64) := by
  cases t with
  | none => simp
  | some t =>
    simp only [Option.map,Option.some.injEq,special]
    exact_mod_cast Iff.rfl

theorem targets_correct (l : Label) (X : Classes H) :
    Arrow (diagram l.vertex) X ↔ ∃ m ∈ l.targets, X = diagram m.vertex := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  rw [arrow_iff]
  cases l with
  | regular t =>
    by_cases h : t = some (-27/64)
    · cases v <;> simp [targets,vertex,edge,cast_special,h,special]
    cases v <;> simp [targets,vertex,edge,cast_special,h,-Option.map_eq_some_iff]
  | _ => cases v <;> simp [targets,vertex,edge]

def size : Option ℕ → ℕ∞
  | some n => n
  | none => ⊤

theorem counts_correct (l : Label) :
    valencies (diagram l.vertex) = (size l.incoming,(l.targets.length : ℕ∞)) := by
  cases l with
  | pure => simpa [vertex,targets,incoming,size] using valencies_pure
  | triple => simpa [vertex,targets,incoming,size] using valencies_triple
  | double => simpa [vertex,targets,incoming,size] using valencies_double
  | regular t =>
    rw [vertex,valencies_regular]
    by_cases h : t = some (-27/64)
    · simp [size,incoming,targets,cast_special,h,special]
    simp [size,incoming,targets,cast_special,h,-Option.map_eq_some_iff]

end Label

theorem Input.answer {x : Input} {l : Label} (h : x.classify = some l) :
    ∃ a : Classes H, Has a.out.val x.cast ∧
      l.table.sparse.Represents a ∧ dimensionsOf a = l.dimensions ∧
      valencies a = (Label.size l.incoming,(l.targets.length : ℕ∞)) ∧
      (∀ b, Arrow a b ↔ ∃ m ∈ l.targets, b = diagram m.vertex) :=
  ⟨_,classify_iff.mp h,l.correct.sparse,l.dimensions_correct.symm,l.counts_correct,
    l.targets_correct⟩

end FiniteHilbert.TerminalQuartic
