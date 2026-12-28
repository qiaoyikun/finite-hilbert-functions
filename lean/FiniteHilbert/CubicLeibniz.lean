import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Complex.Basic

/-!
# Infinitesimal stabilizer of the binary cubic pencil

Products of a quadratic correction with two radical generators vanish.
-/

noncomputable section
namespace FiniteHilbert.Terminal.CubicPair

variable {R : Type} [CommRing R] [Algebra ℂ R] {X Y U V : R}
    {a b c d : ℂ}

theorem coefficients (D : Derivation ℂ R R) (h₁ : X^3 = Y^3) (h₂ : X^2*Y = 0)
    (hu : X^2 * U = 0) (hv : Y^2 * V = 0) (hy : X^2 * V = 0) (hx : X*Y*U = 0)
    (hi : ∀ {s t : ℂ}, algebraMap ℂ R s * X^3 +
      algebraMap ℂ R t * (Y^2 * X) = 0 → s = 0 ∧ t = 0)
    (hX : D X = algebraMap ℂ R a * X + algebraMap ℂ R b * Y + U)
    (hY : D Y = algebraMap ℂ R c * X + algebraMap ℂ R d * Y + V) :
    a = d ∧ b = 0 ∧ c = 0 := by
  have h := congrArg D h₁
  have g := congrArg D h₂
  simp only [D.leibniz,D.leibniz_pow,hX,hY,smul_eq_mul,nsmul_eq_mul,map_zero] at h g
  norm_num at h g
  obtain ⟨ha,_⟩ := hi (s := 3*(a-d)) (t := -(3*c)) (by
    simp only [map_mul,map_sub,map_neg,map_ofNat]
    linear_combination h - 3 * algebraMap ℂ R b * h₂ - 3 * hu + 3 * hv -
      3 * algebraMap ℂ R d * h₁)
  obtain ⟨hc,hb⟩ := hi (s := c) (t := 2*b) (by
    simp only [map_mul,map_ofNat]
    linear_combination g - (algebraMap ℂ R d + 2*algebraMap ℂ R a)*h₂ - hy - 2*hx)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (by norm_num)),
    (mul_eq_zero.mp hb).resolve_left (by norm_num),hc⟩

end FiniteHilbert.Terminal.CubicPair
