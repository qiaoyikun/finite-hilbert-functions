import FiniteHilbert.FlagFormulas
import FiniteHilbert.FlagFixed
import FiniteHilbert.FlagGlue
import FiniteHilbert.Layers

/-!
# The quartic count for F10

The six numbers on the terminal layer are read at the images of
the ordinary labels. This gives the same recurrence for every layer,
including the transition where four labels split.
-/

noncomputable section
namespace FiniteHilbert.Flags

open Ternary Fixed

/-- Number of paths from each entry with r ordinary layers left. -/
def entry : ℕ → Fin 6 → ℕ
  | 0, i => ways (terminal.enum (lastIndex i))
  | m+1, i => ways ((layers m).first.send (body.enum i))

theorem next_entry (r : ℕ) (i : Fin 6) :
    entry (r+1) i = entry r i + ((body.children i).map (entry (r+1))).sum := by
  cases r with
  | zero =>
    rw [entry.eq_2,layers,prepend_ways,child_sum]
    rfl
  | succ m =>
    rw [entry.eq_2,layers,prepend_ways,child_sum]
    rfl

/-- Path counts in a single layer, in the order 22, 21, 20, 11, 10, 00. -/
structure Six (k : ℕ) (w : Fin 6 → ℕ) : Prop where
  c22 : w 0 + (k+2).choose 2 = 2*(k+3).choose 4 + 4
  c21 : w 1 + (k+1) = 2*(k+2).choose 3
  c20 : w 2 = (k+1).choose 2
  c11 : w 3 + 1 = (k+1).choose 2
  c10 : w 4 = k
  c00 : w 5 = 1

theorem six_step {k : ℕ} {v w : Fin 6 → ℕ} (h : Six k w)
    (hv : ∀ i, v i = w i + ((body.children i).map v).sum) :
    Six (k+1) v := by
  have a : v 0 = w 0 + v 1 := by simpa [body] using hv 0
  have b : v 1 = w 1 + (v 2 + v 3) := by simpa [body] using hv 1
  have c : v 2 = w 2 + v 4 := by simpa [body] using hv 2
  have d : v 3 = w 3 + v 4 := by simpa [body] using hv 3
  have e : v 4 = w 4 + v 5 := by simpa [body] using hv 4
  have f : v 5 = w 5 := by simpa [body] using hv 5
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  have p : (k+2).choose 2 = k+1 + (k+1).choose 2 := by
    rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]
  have q : (k+3).choose 3 = (k+2).choose 2 + (k+2).choose 3 :=
    Nat.choose_succ_succ (k+2) 2
  have t : (k+4).choose 4 = (k+3).choose 3 + (k+3).choose 4 :=
    Nat.choose_succ_succ (k+3) 3
  have u : (k+3).choose 2 = k+2 + (k+2).choose 2 := by
    rw [Nat.choose_succ_succ (k+2) 1,Nat.choose_one_right]
  constructor <;> (try simp only [Nat.add_assoc,Nat.reduceAdd]) <;> omega


theorem layer_paths (r : ℕ) : Six (r+2) (entry r) := by
  induction r with
  | zero =>
    constructor <;> simp only [entry,terminal_ways] <;> decide
  | succ m ih => exact six_step ih (next_entry m)

theorem layers_count (m : ℕ) :
    Nat.card (Flag (layers m).V) + (m+5).choose 2 = 2*(m+6).choose 4 + 4 := by
  rw [top_count _ (layers m).top]
  exact (layer_paths (m+1)).c22

theorem quartic_eq (k : ℕ) :
    quartic k = 2*(k+3).choose 4 + 4 - (k+2).choose 2 := by
  rw [Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_descFactorial_div_factorial]
  rfl

theorem ternary_count (m : ℕ) : Nat.card (Flag (layers m).V) = quartic (m+3) := by
  rw [quartic_eq]
  exact Nat.eq_sub_of_add_eq (layers_count m)

end FiniteHilbert.Flags
