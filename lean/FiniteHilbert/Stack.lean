import FiniteHilbert.Glue
import Mathlib.Tactic.LinearCombination

/-!
# Layered diagrams

A stack has a first layer and a distinguished top element in that layer.
The construction applies both to the unbounded binary diagrams of F4 and
to the layers indexed by p in F10.
-/

noncomputable section
namespace FiniteHilbert

structure Diagram where
  V : Type
  [order : PartialOrder V]
  [finite : Finite V]

attribute [instance] Diagram.order Diagram.finite

def Diagram.of (P : Type) [PartialOrder P] [Finite P] : Diagram := ⟨P⟩

/-- A stack whose first layer is indexed by P with top p. -/
structure Stack {P : Type} [PartialOrder P] (p : P) extends Diagram where
  first : Link P V
  top : IsTop (first.send p)
  bot : V
  bottom : IsBot bot

namespace Stack

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {p : P} {q : Q}

def prepend [Finite P] (S : Stack q) (f : Link P Q) (hp : IsTop p) (h : f.send p = q) :
    Stack p where
  V := Glue (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V)
  first := ⟨Glue.upper, fun _ _ h ↦ Glue.upper_lt.mpr h⟩
  top := Glue.top _ p hp (by
    change IsTop (S.first.send (f.send p))
    rw [h]
    exact S.top)
  bot := Glue.lower S.bot
  bottom := Glue.bottom _ _ S.bottom

theorem vertices [Finite P] (S : Stack q) (f : Link P Q) (hp : IsTop p) (h : f.send p = q) :
    Nat.card (S.prepend f hp h).V = Nat.card P + Nat.card S.V :=
  Glue.vertices (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V)

theorem covers [Finite P] (S : Stack q) (f : Link P Q) (hp : IsTop p) (h : f.send p = q) :
    coverCount (S.prepend f hp h).V = coverCount P + coverCount S.V + Nat.card P :=
  Glue.covers (⟨S.first.send ∘ f.send, S.first.strict.comp f.strict⟩ : Link P S.V)

def single (p : P) [Finite P] (hp : IsTop p) (b : P) (hb : IsBot b) : Stack p where
  V := P
  first := ⟨id, fun _ _ h ↦ h⟩
  top := hp
  bot := b
  bottom := hb

end Stack

namespace Binary

/-- In a row of width j+1 the displayed label k is j+1 minus the Fin index.
The specialization across rows keeps k unchanged. -/
def step (j : ℕ) : Link (Fin (j+1)) (Fin (j+2)) :=
  ⟨Fin.succ, fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h⟩

/-- The m+1 consecutive rows have widths j+1 through j+m+1. -/
def rows (j : ℕ) : (m : ℕ) → Stack (Fin.last j)
  | 0 => Stack.single (Fin.last j) Fin.le_last 0 Fin.zero_le
  | m+1 => (rows (j+1) m).prepend (step j) Fin.le_last (Fin.succ_last j)

theorem rows_vertices (j m : ℕ) :
    2 * Nat.card (rows j m).V = (m+1)*(2*(j+1)+m) := by
  induction m generalizing j with
  | zero =>
    change 2 * Nat.card (Fin (j+1)) = _
    simp
  | succ m ih =>
    rw [rows, Stack.vertices, Nat.card_fin]
    linear_combination ih (j+1)

theorem rows_covers (j m : ℕ) :
    coverCount (rows j m).V + (m+1) + (j+m+1) = 2 * Nat.card (rows j m).V := by
  induction m generalizing j with
  | zero =>
    change coverCount (Fin (j+1)) + _ + _ = 2 * Nat.card (Fin (j+1))
    rw [chain_coverCount, Nat.card_fin]
    omega
  | succ m ih =>
    rw [rows, Stack.covers, Stack.vertices, chain_coverCount, Nat.card_fin]
    have := ih (j+1)
    omega

/-- With a = t+1 copies of 2, a single final 1 gives two chains. -/
def ladder (t : ℕ) := rows t 1

theorem ladder_counts (t : ℕ) :
    Nat.card (ladder t).V = 2*(t+1)+1 ∧ coverCount (ladder t).V = 3*(t+1)-1 := by
  unfold ladder
  have hv := rows_vertices t 1
  have he := rows_covers t 1
  omega

/-- With a = t+1 copies of 2 and at least 2t final ones, use rows 1 through a. -/
def triangle (t : ℕ) := rows 1 t

theorem triangle_counts (t : ℕ) :
    Nat.card (triangle t).V = (t+1)*(t+4)/2 ∧
    coverCount (triangle t).V = (t+1)^2+(t+1)-1 := by
  unfold triangle
  have hv := rows_vertices 1 t
  have he := rows_covers 1 t
  have he' : coverCount (rows 1 t).V + 1 = (t+1)^2+(t+1) := by
    linear_combination he + hv
  rw [Nat.add_comm (2*(1+1)) t] at hv
  change 2 * Nat.card (rows 1 t).V = (t+1)*(t+4) at hv
  rw [← hv, ← he']
  omega

end Binary
end FiniteHilbert
