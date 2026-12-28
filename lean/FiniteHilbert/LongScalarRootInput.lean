import FiniteHilbert.LongScalarAnswer
import FiniteHilbert.BinaryExpand

/-! A second input format with actual finite roots, including repetitions. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {n d e : ℕ} {a b : ℕ → ℚ}
variable (hd : 2 ≤ d) (hl : d < e)

open BinaryForms

def fromRoots (xs : List ℚ) := expandFactors (xs.map Neg.neg)

theorem fromRoots_length (xs : List ℚ) : (fromRoots xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [fromRoots] at ih
    simp [fromRoots,expandFactors,timesLinear,ih]

theorem fromRoots_correct (xs : List ℚ) (hr : xs.length ≤ n) :
    polynomial n (entries (fromRoots xs)) = split (Rat.castHom ℂ ∘ xs.get) := by
  symm
  apply polynomial_of_coeff (by simpa using hr)
  intro i _
  change _ = Rat.castHom ℂ _
  rw [entries,fromRoots,expandFactors_coeff,List.map_map]
  conv_rhs => lhs; arg 1; arg 2; rw [← List.ofFn_get xs]
  rw [List.map_ofFn,List.prod_ofFn]
  simp [split,sub_eq_add_neg,Function.comp_def]

theorem roots_class (xs : List ℚ) (hr : xs.length ≤ d-2) :
    ofInput hd hl (entries (fromRoots xs)) = algebra hd hl.le (Rat.castHom ℂ ∘ xs.get) := by
  rw [ofInput,fromRoots_correct xs hr]
  rfl

end FiniteHilbert.LongScalar
