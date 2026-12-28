import FiniteHilbert.IntegerLinearization
import FiniteHilbert.QuaternaryRational

/-! Integral representatives for all rational simple parameters. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

def movingMatrices (t : RationalParameter) : MatrixPair :=
  match t.val with
  | none => sparse 0 1 1
  | some u => if u = 0 then sparse 1 0 1 else sparse u.num u.num u.den

theorem denominator (u : ℚ) :
    ((u.den : ℤ) : ℂ) ≠ 0 ∧ (u.num : ℂ) = ((u.den : ℤ) : ℂ) * (u : ℂ) := by
  have hd : (u.den : ℂ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hr : (u.num : ℂ) / (u.den : ℂ) = u := by
    exact_mod_cast u.num_div_den
  rw [Int.cast_natCast,mul_comm]
  exact ⟨hd,(div_eq_iff hd).mp hr⟩

theorem moving_integral (t : RationalParameter) :
    law (movingMatrices t).realize ∈ orbit (generic (Label.parameter t)) := by
  have h := moving_model (Label.parameter t)
  rcases t with ⟨(_ | u),ht⟩
  · change law (linearization 0 1) ∈ _ at h
    exact sparse_orbit h (d := 1) (by norm_num) (by norm_num) (by norm_num)
  change law (linearization (TerminalQuartic.Q.regular (some (u : ℂ))).a
    (TerminalQuartic.Q.regular (some (u : ℂ))).b) ∈ _ at h
  by_cases hz : u = 0
  · simp only [TerminalQuartic.Q.regular,hz,Rat.cast_zero,if_pos,TerminalQuartic.normal] at h
    subst u
    exact sparse_orbit h (d := 1) (by norm_num) (by norm_num) (by norm_num)
  have hc : (u : ℂ) ≠ 0 := by exact_mod_cast hz
  simp only [TerminalQuartic.Q.regular,if_neg hc,TerminalQuartic.normal] at h
  simp only [movingMatrices,if_neg hz]
  exact sparse_orbit h (denominator u).1 (denominator u).2 (denominator u).2

end FiniteHilbert.Segre.Four
