import HilbertModality.EightFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

open Binary Binary.Eight Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

/- Binary.Eight.double uses the same induction. Keep its lower bound three
so only the simple-root cases that can occur are counted. -/
theorem double_range (hn : maximal A^(e+1) = ⊥) (hl : 3 ≤ e) (h : Gen A x y)
    {p : A.carrier} (he : x*y^2 = x^3*p) :
    ∃ (z : A.carrier) (k : ℕ), Gen A x z ∧ k+3 ≤ e+1 ∧ x*z^2 = x^(k+3) := by
  have hx := (h.vanish hn).1
  suffices H : ∀ l j : ℕ, e ≤ l+j+2 → ∀ y p, Gen A x y → x*y^2 = x^(j+3)*p →
      ∃ (z : A.carrier) (k : ℕ), Gen A x z ∧ k+3 ≤ e+1 ∧ x*z^2 = x^(k+3) from
    H e 0 (by omega) y p h he
  intro l
  induction l with
  | zero =>
    intro j hj y p hg hp
    exact ⟨y,e-2,hg,by omega,by rw [hp,pow_eq_zero_of_le
      (by omega : e+1 ≤ j+3) hx,zero_mul,show e-2+3=e+1 by omega,hx]⟩
  | succ l ih =>
    intro j hj y p hg hp
    by_cases hi : e+1 ≤ j+3
    · exact ⟨y,e-2,hg,by omega,by rw [hp,pow_eq_zero_of_le hi hx,zero_mul,
        show e-2+3=e+1 by omega,hx]⟩
    by_cases hu : IsUnit p
    · obtain ⟨r,hr,hr'⟩ := unit_root hn hu
      obtain ⟨d,hd⟩ := hr.exists_right_inv
      have hd' : IsUnit d := isUnit_of_mul_eq_one d r (by rw [mul_comm,hd])
      refine ⟨_,j,hg.scale hd',by omega,?_⟩
      rw [mul_pow,mul_left_comm,hp,← hr',mul_left_comm,← mul_pow,mul_comm d r,hd,one_pow,mul_one]
    obtain ⟨a,b,rfl⟩ := hg.write _ hu
    obtain ⟨c,hc⟩ := (unit_two A).exists_right_inv
    let t := b*c
    have ht : b = 2*t := by unfold t;linear_combination -b*hc
    apply ih (j+1) (by omega) _ (a+t^2*x^(j+1)) (hg.shear (t*x^(j+1)))
    rw [ht] at hp
    simp only [pow_succ] at hp ⊢
    linear_combination hp
end FiniteHilbert.Eight
