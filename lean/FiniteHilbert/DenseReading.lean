import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! A bounded list of coefficients read in a field embedded in the complex numbers. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


/-- Only the entries from 0 to n matter. -/
structure Reads (φ : K →+* ℂ) (n : ℕ) (a : ℕ → K) (p : ℂ[X]) : Prop where
  bound : p.natDegree ≤ n
  coeff : ∀ i, i ≤ n → φ (a i) = p.coeff i

variable [DecidableEq K] [DecidableEq L]

def last (n : ℕ) (a : ℕ → K) : ℕ :=
  (Finset.range (n+1)).sup fun i ↦ if a i = 0 then 0 else i

theorem last_le (n : ℕ) (a : ℕ → K) : last n a ≤ n := by
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_range] at hi
  split <;> omega

theorem last_map (ι : K →+* L) (n : ℕ) (a : ℕ → K) :
    last n (ι ∘ a) = last n a := by
  simp [last,map_eq_zero_iff ι ι.injective]

theorem Reads.last_eq (h : Reads φ n a p) : last n a = p.natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [Finset.mem_range] at hi
    split
    · exact Nat.zero_le _
    rename_i hn
    apply le_of_not_gt
    intro hlt
    exact hn ((map_eq_zero_iff φ φ.injective).mp
      ((h.coeff i (by omega)).trans (coeff_eq_zero_of_natDegree_lt hlt)))
  by_cases hp : p = 0
  · simp [hp]
  have hne : a p.natDegree ≠ 0 := by
    rw [← map_ne_zero_iff φ φ.injective,h.coeff _ h.bound]
    exact leadingCoeff_ne_zero.mpr hp
  have he := Finset.le_sup (f := fun i ↦ if a i = 0 then 0 else i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h.bound))
  simpa only [hne,if_false] using he

theorem Reads.lead (h : Reads φ n a p) :
    φ (a (last n a)) = p.leadingCoeff := by rw [h.last_eq,h.coeff _ h.bound,leadingCoeff]

theorem Reads.zero_iff (h : Reads φ n a p) :
    a (last n a) = 0 ↔ p = 0 := by
  rw [← map_eq_zero_iff φ φ.injective,h.lead,leadingCoeff_eq_zero]

end FiniteHilbert.Dense
