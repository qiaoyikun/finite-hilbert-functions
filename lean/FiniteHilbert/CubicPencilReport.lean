import FiniteHilbert.CubicPencilClassifier
import FiniteHilbert.SignedValencies
import FiniteHilbert.SignedIntegral

/-!
# Complete data returned by the rational pencil calculator
-/
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil


open Moduli Calculator
open scoped ENat

namespace Label

def targets : Label → List Label
  | .pure => []
  | .triple | .plus | .minus => [.pure]
  | .regular t =>
    if t = some 1 then [.triple,.plus]
    else if t = some (-1) then [.triple,.minus]
    else [.triple]

def incoming : Label → Option ℕ
  | .pure => some 3
  | .triple => none
  | .plus | .minus => some 1
  | .regular _ => some 0

def presentation : Label → ℕ
  | .pure => 1
  | .regular _ => 3
  | _ => 2

def dimensions (l : Label) : Dimensions := dimensionData H l.presentation

theorem dimensions_correct (l : Label) : l.dimensions = dimensionsOf (diagram l.vertex) := by
  apply dimensionData_spec
  rw [BinaryPencil.dimensions]
  cases l <;> rfl

theorem nodup (l : Label) : l.targets.Nodup := by
  cases l <;> simp [targets]
  split_ifs <;> simp

theorem cast_plus (t : Option ℚ) : t.map (Rat.cast : ℚ → ℂ) = some 1 ↔ t = some 1 := by
  cases t with
  | none => simp
  | some t =>
    simp only [Option.map,Option.some.injEq]
    exact_mod_cast Iff.rfl

theorem cast_minus (t : Option ℚ) : t.map (Rat.cast : ℚ → ℂ) = some (-1) ↔ t = some (-1) := by
  cases t with
  | none => simp
  | some t =>
    simp only [Option.map,Option.some.injEq]
    exact_mod_cast Iff.rfl

theorem targets_correct (l : Label) (X : Classes H) :
    Arrow (diagram l.vertex) X ↔ ∃ m ∈ l.targets, X = diagram m.vertex := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  rw [covers]
  cases l with
  | regular t =>
    by_cases h : t = some 1
    · subst t
      cases v <;> simp [vertex,targets,show (1 : ℂ) ≠ -1 by norm_num]
    by_cases g : t = some (-1)
    · subst t
      cases v <;> simp [vertex,targets,h,show (-1 : ℂ) ≠ 1 by norm_num]
    cases v <;> simp [targets,vertex,cast_plus,cast_minus,h,g,-Option.map_eq_some_iff]
  | _ => cases v <;> simp [targets,vertex]

def size : Option ℕ → ℕ∞
  | some n => n
  | none => ⊤

theorem counts_correct (l : Label) :
    valencies (diagram l.vertex) = (size l.incoming,(l.targets.length : ℕ∞)) := by
  cases l with
  | pure => simpa [vertex,targets,incoming,size] using valencies_pure
  | triple => simpa [vertex,targets,incoming,size] using valencies_triple
  | plus => simpa [vertex,targets,incoming,size] using valencies_plus
  | minus => simpa [vertex,targets,incoming,size] using valencies_minus
  | regular t =>
    rw [vertex,valencies_regular]
    simp only [exceptional,cast_plus,cast_minus,targets,size,incoming]
    split_ifs <;> simp_all

end Label

theorem Input.answer {x : Input} {l : Label} (h : x.classify = some l) :
    ∃ a : Classes H, HasRows a.out.val x.r.cast x.s.cast ∧
      l.table.sparse.Represents a ∧ dimensionsOf a = l.dimensions ∧
      valencies a = (Label.size l.incoming,(l.targets.length : ℕ∞)) ∧
      (∀ b, Arrow a b ↔ ∃ m ∈ l.targets, b = diagram m.vertex) :=
  ⟨_,classify_iff.mp h,l.correct.sparse,l.dimensions_correct.symm,l.counts_correct,
    l.targets_correct⟩

end FiniteHilbert.BinaryPencil
