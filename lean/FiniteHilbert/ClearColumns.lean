import FiniteHilbert.PencilPivotCriterion
import Mathlib.Algebra.GCDMonoid.Finset

/-! The least common denominator and the integral columns of any rational pencil. -/
open HilbertModality Module
namespace FiniteHilbert.SymSq

abbrev RationalColumns (n : ℕ) := Sym2 (Fin n) → Fin 2 → ℚ

namespace RationalColumns

variable {n : ℕ} (M : RationalColumns n)

def denominator := Finset.univ.lcm fun z : Sym2 (Fin n) × Fin 2 ↦ (M z.1 z.2).den

def cleared : Columns n := fun p i ↦
  ((denominator M / (M p i).den : ℕ) : ℤ) * (M p i).num

theorem positive : 0 < denominator M := by
  rw [Nat.pos_iff_ne_zero,denominator,Ne,Finset.lcm_eq_zero_iff]
  exact fun ⟨_,_,e⟩ ↦ Rat.den_ne_zero _ e

theorem divides (d : ℕ) : denominator M ∣ d ↔ ∀ p i, (M p i).den ∣ d := by
  simp [denominator,Finset.lcm_dvd_iff]

theorem cast (p i) :
    (cleared M p i : ℂ) = (denominator M : ℂ) * (M p i : ℂ) := by
  have h := (divides M _).mp (dvd_refl _) p i
  rw [cleared,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero h,Rat.cast_def]
  ring

theorem writes {A : Projection n 2} (h : ∀ p i, (M p i : ℂ) = A (basis n p) i) :
    (cleared M).Writes A (denominator M : ℂ) :=
  ⟨by exact_mod_cast (positive M).ne',fun p i ↦ by rw [cast,h]⟩

end RationalColumns

end FiniteHilbert.SymSq
