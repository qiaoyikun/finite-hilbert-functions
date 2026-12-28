import FiniteHilbert.BinaryMonic

/-!
# Computing the first monic chart of a binary form

The input is in binomial coordinates, including the coefficient of X^d.
The shifted coefficients are ordinary coefficients.
-/

namespace FiniteHilbert.BinaryForms

variable {K T : Type*} [Field K] [Field T] {d s : ℕ} {b : ℕ → K}

def coeffAt (d : ℕ) (b : ℕ → K) (s : K) (j : ℕ) :=
  ∑ i : Fin (d+1), ((d.choose i.val : K) * b i.val) * ((i.val.choose j : K) * s^(i.val-j))

def normalizedAt (d : ℕ) (b : ℕ → K) (s : K) (j : ℕ) :=
  coeffAt d b s j / ((d.choose j : K) * coeffAt d b s 0)

theorem coeffAt_map (ι : K →+* T) (d : ℕ) (b : ℕ → K) (s : K) (j : ℕ) :
    ι (coeffAt d b s j) = coeffAt d (ι ∘ b) (ι s) j := by
  simp [coeffAt]

theorem normalizedAt_map (ι : K →+* T) (d : ℕ) (b : ℕ → K) (s : K) :
    ι ∘ normalizedAt d b s = normalizedAt d (ι ∘ b) (ι s) := by
  ext j
  simp [normalizedAt,coeffAt_map]

variable [DecidableEq K]

def pivot? (d : ℕ) (b : ℕ → K) : Option ℕ :=
  (List.range (d+1)).find? fun i ↦ decide (coeffAt d b (i : K) 0 ≠ 0)

theorem pivot_some (h : pivot? d b = some s) : s ≤ d ∧ coeffAt d b (s : K) 0 ≠ 0 :=
  ⟨Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h)),
    by simpa using List.find?_some h⟩

theorem pivot_eq_none :
    pivot? d b = none ↔ ∀ i, i ≤ d → coeffAt d b (i : K) 0 = 0 := by
  simp [pivot?,List.find?_eq_none,Nat.lt_succ_iff]

end FiniteHilbert.BinaryForms
