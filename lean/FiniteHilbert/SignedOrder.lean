import FiniteHilbert.SignedLabels

/-!
# The order on signed quartics

The two double-double vertices each have one regular class above
them. All regular vertices have the triple vertex immediately below.
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

def level : Vertex → ℕ
  | .pure => 0
  | .regular _ => 2
  | _ => 1

def Below (w v : Vertex) : Prop :=
  w = v ∨ w = .pure ∨
    (w = triple ∧ ∃ t, v = regular t) ∨
    (w = plus ∧ v = regular (some 1)) ∨
    (w = minus ∧ v = regular (some (-1)))

theorem level_lt (h : Below w v) (hn : w ≠ v) : level w < level v := by
  rcases h with e|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hn e).elim
  · cases v <;> simp_all [level]
  all_goals simp [level]

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := Or.inl rfl
  le_antisymm w v h g := by
    by_contra hn
    exact (level_lt h hn).not_ge (level_lt g (Ne.symm hn)).le
  le_trans a b c hab hbc := by
    rcases hab with rfl|hp|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hbc
    · exact .inr (.inl hp)
    all_goals
      simp [Below] at hbc
      subst c
      simp [Below]

theorem below_iff : w ≤ v ↔ Below w v := Iff.rfl

def edge (v w : Vertex) : Prop := w ≤ v ∧ level w + 1 = level v

theorem level_strict (h : w < v) : level w < level v := level_lt h.le h.ne

theorem edge_iff : edge v w ↔ w ⋖ v := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨lt_of_le_of_ne h (fun he ↦ ?_),?_⟩
    · rw [he] at e
      omega
    · intro u i j
      have := level_strict i
      have := level_strict j
      omega
  · rintro ⟨h,hn⟩
    refine ⟨h.le,?_⟩
    have hr := level_strict h
    rcases below_iff.mp h.le with e|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (h.ne e).elim
    · cases v with
      | regular t =>
        exact (hn (c := triple) (by simp [lt_iff_le_not_ge,below_iff,Below])
          (by simp [lt_iff_le_not_ge,below_iff,Below])).elim
      | _ => simp_all [level]
    all_goals rfl

end FiniteHilbert.BinaryPencil
