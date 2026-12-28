import FiniteHilbert.BinaryTables
import FiniteHilbert.BinaryRescale
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Integral representatives for rational binomial coefficients

Only the positive indices through d enter the common denominator.
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} (t : ℕ → ℚ)

def common (d : ℕ) (t : ℕ → ℚ) : ℕ :=
  (Finset.Icc 1 d).lcm fun i ↦ (t i).den

def scaledEntry (m i : ℕ) (x : ℚ) : ℤ :=
  ((m ^ i / x.den : ℕ) : ℤ) * x.num

def cleared (d : ℕ) (t : ℕ → ℚ) (i : ℕ) : ℤ :=
  scaledEntry (common d t) i (t i)

theorem common_ne (d : ℕ) : common d t ≠ 0 := by
  rw [common,Ne,Finset.lcm_eq_zero_iff]
  exact fun ⟨_,_,he⟩ ↦ Rat.den_ne_zero _ he

theorem cleared_cast {i} (hi : 0 < i) (hd : i ≤ d) :
    (cleared d t i : ℂ) = (common d t : ℂ)^i * (t i : ℂ) := by
  have hv : (t i).den ∣ common d t :=
    Finset.dvd_lcm (f := fun j ↦ (t j).den) (Finset.mem_Icc.mpr ⟨hi,hd⟩)
  have hn := hv.trans (dvd_pow_self (common d t) hi.ne')
  rw [cleared,scaledEntry,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hn,Nat.cast_pow,Rat.cast_def]
  ring

def rationalTables (d : ℕ) (t : ℕ → ℚ) := integerTables d (cleared d t)

theorem rationalTables_correct (hd : 2 ≤ d) :
    (rationalTables d t).1.Represents (atRelation hd (fun i ↦ t i)) ∧
    (rationalTables d t).2.Represents (atOutput hd (fun i ↦ t i)) := by
  have hn : (common d t : ℂ) ≠ 0 := by exact_mod_cast common_ne t d
  obtain ⟨he,hf⟩ := scale_classes hd (t := fun i ↦ t i) (z := fun i ↦ cleared d t i)
    hn (fun _ ↦ cleared_cast t)
  rw [he,hf]
  exact integerTables_correct hd _

end FiniteHilbert.BinaryForms
