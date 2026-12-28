import FiniteHilbert.BinaryFactors
import Mathlib.Algebra.BigOperators.Fin

/-!
# Expanding a split relation without enumerating subsets

Lists are in ascending powers of X, padding by zero after the last entry.
Each factor X+a requires only the previous row.
-/

namespace FiniteHilbert.BinaryForms

variable {K : Type*} [Field K] {d : ℕ}

def timesLinear (a : K) (s : List K) : List K :=
  List.ofFn fun i : Fin (s.length+1) ↦
    (if i.val = 0 then 0 else s.getD (i.val-1) 0) + a * s.getD i.val 0

theorem timesLinear_entry (a : K) (s : List K) (i : ℕ) :
    (timesLinear a s).getD i 0 =
    (if i = 0 then 0 else s.getD (i-1) 0) + a * s.getD i 0 := by
  by_cases hi : i < s.length+1
  · rw [timesLinear,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
  rw [List.getD_eq_default _ _ (by simp [timesLinear]; omega),
    List.getD_eq_default s _ (n := i-1) (by omega),List.getD_eq_default s _ (by omega)]
  simp

def expandFactors : List K → List K
  | [] => [1]
  | a :: l => timesLinear a (expandFactors l)

open Polynomial

theorem expandFactors_coeff (ι : K →+* ℂ) (u : List K) (i : ℕ) :
    ι ((expandFactors u).getD i 0) =
    ((u.map fun a ↦ Polynomial.X + C (ι a)).prod).coeff i := by
  induction u generalizing i with
  | nil =>
    cases i <;> simp [expandFactors,List.getD,coeff_one]
  | cons a u ih =>
    rw [expandFactors,timesLinear_entry,map_add,map_mul,ih,List.map_cons,
      List.prod_cons,add_mul,coeff_add,coeff_C_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp
      exact ih i

theorem expand_affine {L : HilbertModality.HF} (ι : K →+* ℂ) (u : Fin (deg L) → K) (i : ℕ) :
    ι ((expandFactors (List.ofFn u)).getD i 0) =
      coefficient L i (affine L (ι ∘ u)) := by
  change _ = (dehom L _).coeff i
  rw [expandFactors_coeff,List.map_ofFn,List.prod_ofFn,affine_polynomial]
  rfl

end FiniteHilbert.BinaryForms
