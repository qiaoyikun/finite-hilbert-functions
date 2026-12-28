import FiniteHilbert.DenseDivision
import Mathlib.Algebra.Polynomial.FieldDivision

/-! A gcd with the derivative removes one copy of every root. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


theorem multiplicity_bound (hp : p ≠ 0) {z : ℂ} (hd : (X-C z)^i ∣ p) :
    i ≤ rootMultiplicity z p := by
  apply le_of_not_gt
  intro h
  exact pow_rootMultiplicity_not_dvd hp z ((pow_dvd_pow _ h).trans hd)

variable {s : ℂ[X]}

theorem Common.nonzero (h : Common p q s) (hp : p ≠ 0) : s ≠ 0 := by
  intro hs
  exact hp (zero_dvd_iff.mp (((h 0).mp (by rw [hs])).1))

theorem Common.derivative (h : Common p (derivative p) s) (hp : p ≠ 0) (z : ℂ) :
    rootMultiplicity z s = rootMultiplicity z p - 1 := by
  obtain ⟨h₁,h₂⟩ := (h _).mp (pow_rootMultiplicity_dvd s z)
  apply le_antisymm
  · by_cases hz : p.IsRoot z
    · have hn : Polynomial.derivative p ≠ 0 := by
        intro he
        have hc := eq_C_of_derivative_eq_zero he
        rw [IsRoot.def,hc,eval_C] at hz
        exact hp (hc.trans (by rw [hz,map_zero]))
      rw [← derivative_rootMultiplicity_of_root hz]
      exact multiplicity_bound hn h₂
    have he := multiplicity_bound hp h₁
    rwa [rootMultiplicity_eq_zero hz] at *
  apply multiplicity_bound (h.nonzero hp)
  exact (h _).mpr
    ⟨(pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd p z),
      (pow_dvd_pow _ (rootMultiplicity_sub_one_le_derivative_rootMultiplicity p z)).trans
        (pow_rootMultiplicity_dvd _ z)⟩

end FiniteHilbert.Dense
