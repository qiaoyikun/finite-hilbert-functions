import FiniteHilbert.SplitOrder
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Two partitions differing at one query of a specified kind. -/
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.LocalTest

variable {n m b j : ℕ} {L M : List ℕ} {mode : Bool}

def steps (L : List ℕ) (j : ℕ) := (L.map fun r ↦ min j r).sum

@[simp] theorem steps_nil (j : ℕ) : steps [] j = 0 := rfl
@[simp] theorem steps_cons (a : ℕ) (L : List ℕ) (j : ℕ) :
    steps (a::L) j = min j a + steps L j := rfl

@[simp] theorem steps_append (L M : List ℕ) (j : ℕ) :
    steps (L++M) j = steps L j + steps M j := by simp [steps]

def readEntry (mode : Bool) (n : ℕ) (L : List ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if mode then steps L i else f (n-i)

structure Shape (n m : ℕ) (L : List ℕ) : Prop where
  positive : ∀ a ∈ L, 0 < a
  sum : L.sum = m
  short : steps L 1 < n

structure Contrast (n m b : ℕ) (mode : Bool) (L M : List ℕ) : Prop where
  left : Shape n m L
  right : Shape n m M
  distinct : ∃ j, steps L j ≠ steps M j
  agree : ∀ {f g}, MinimumPair n f (steps L) → MinimumPair n g (steps M) →
    ∀ i, 1 ≤ i → 2*i ≤ m → i ≠ b → readEntry mode n L f i = readEntry mode n M g i

theorem Contrast.not_perm (h : Contrast n m b mode L M) : ¬ L.Perm M := by
  intro hp
  obtain ⟨i,hi⟩ := h.distinct
  exact hi (hp.map (fun a ↦ min i a)).sum_eq

end FiniteHilbert.Segre.LocalTest
