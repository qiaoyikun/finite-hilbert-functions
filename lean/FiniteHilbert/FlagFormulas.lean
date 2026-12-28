import Mathlib.Data.Nat.Factorial.Basic

/-!
# Product formulas for the growing counts
-/

namespace FiniteHilbert.Flags

/-- Compute a Catalan number using products instead of the recursive convolution. -/
def fastCatalan (n : ℕ) := ((2*n).descFactorial n / n.factorial) / (n+1)

/-- The closed formula in terms of the actual column length k. -/
def quartic (k : ℕ) :=
  2 * ((k+3).descFactorial 4 / 24) + 4 - (k+2).descFactorial 2 / 2

end FiniteHilbert.Flags
