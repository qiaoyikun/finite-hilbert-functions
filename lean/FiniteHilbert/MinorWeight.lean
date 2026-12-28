import FiniteHilbert.LocalMinorTest

/-! Moving the known power of X into the order of vanishing. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem remove_weight (p : ℂ[X]) (r e : ℕ) :
    (X : ℂ[X])^r ∣ Polynomial.X^e * p ↔ (X : ℂ[X])^(r-e) ∣ p := by
  rcases le_total r e with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow _ h) p) (one_dvd _)
  nth_rw 1 [← Nat.add_sub_of_le h]
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero e X_ne_zero)]

theorem unweight (t : ℂ) (e r : ℕ) :
    localSpace t e r = localSpace t 0 (r-e) := by
  ext F
  simp only [localSpace,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq,pow_zero,one_mul,remove_weight]

theorem local_mono (t : ℂ) (e : ℕ) {r s : ℕ} (h : r ≤ s) :
    localSpace t e s ≤ localSpace t e r := by
  rintro F ⟨p,hp,hd⟩
  exact ⟨p,hp,(pow_dvd_pow _ h).trans hd⟩

end FiniteHilbert.SymSq.Minors
