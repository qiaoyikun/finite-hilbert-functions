import FiniteHilbert.TerminalQuartic

/-!
# Evaluating quartics under arbitrary linear substitutions

The determinant may vanish. This is important for polynomial tests
at arbitrary radical vectors.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

def Q.change (q : Q) (r s t u : ℂ) : Q :=
  ⟨r^4*q.a + 4*r^3*s*q.b + 6*r^2*s^2*q.c + 4*r*s^3*q.d + s^4*q.e,
    r^3*t*q.a + (r^3*u+3*r^2*s*t)*q.b + (3*r^2*s*u+3*r*s^2*t)*q.c + (3*r*s^2*u+s^3*t)*q.d + s^3*u*q.e,
    r^2*t^2*q.a + (2*r*s*t^2+2*r^2*t*u)*q.b +
      (s^2*t^2+4*r*s*t*u+r^2*u^2)*q.c + (2*s^2*t*u+2*r*s*u^2)*q.d + s^2*u^2*q.e,
    r*t^3*q.a + (s*t^3+3*r*t^2*u)*q.b + (3*s*t^2*u+3*r*t*u^2)*q.c + (3*s*t*u^2+r*u^3)*q.d + s*u^3*q.e,
    t^4*q.a + 4*t^3*u*q.b + 6*t^2*u^2*q.c + 4*t*u^3*q.d + u^4*q.e⟩

def Q.times (q : Q) (l : ℂ) : Q := ⟨q.a*l,q.b*l,q.c*l,q.d*l,q.e*l⟩

variable {A : LocalModel} {x y z : A.carrier} {q : Q}
local notation "φ" => algebraMap ℂ A.carrier

structure Values {A : LocalModel} (x y z : A.carrier) (q : Q) : Prop where
  h₀ : x^4 = algebraMap ℂ A.carrier q.a*z
  h₁ : x^3*y = algebraMap ℂ A.carrier q.b*z
  h₂ : x^2*y^2 = algebraMap ℂ A.carrier q.c*z
  h₃ : x*y^3 = algebraMap ℂ A.carrier q.d*z
  h₄ : y^4 = algebraMap ℂ A.carrier q.e*z

theorem Values.change (h : Values (A := A) x y z q) (r s t u : ℂ) :
    Values (A := A) (φ r*x+φ s*y) (φ t*x+φ u*y) z (q.change r s t u) := by
  constructor
  all_goals simp only [Q.change,map_add,map_mul,map_pow,map_ofNat]
  · linear_combination φ r^4*h.h₀ +
      4*φ r^3*φ s*h.h₁ +
      6*φ r^2*φ s^2*h.h₂ +
      4*φ r*φ s^3*h.h₃ +
      φ s^4*h.h₄
  · linear_combination φ r^3*φ t*h.h₀ +
      (φ r^3*φ u+3*φ r^2*φ s*φ t)*h.h₁ +
      (3*φ r^2*φ s*φ u+3*φ r*φ s^2*φ t)*h.h₂ +
      (3*φ r*φ s^2*φ u+φ s^3*φ t)*h.h₃ +
      φ s^3*φ u*h.h₄
  · linear_combination φ r^2*φ t^2*h.h₀ +
      (2*φ r*φ s*φ t^2+2*φ r^2*φ t*φ u)*h.h₁ +
      (φ s^2*φ t^2+4*φ r*φ s*φ t*φ u+φ r^2*φ u^2)*h.h₂ +
      (2*φ s^2*φ t*φ u+2*φ r*φ s*φ u^2)*h.h₃ +
      φ s^2*φ u^2*h.h₄
  · linear_combination φ r*φ t^3*h.h₀ +
      (φ s*φ t^3+3*φ r*φ t^2*φ u)*h.h₁ +
      (3*φ s*φ t^2*φ u+3*φ r*φ t*φ u^2)*h.h₂ +
      (3*φ s*φ t*φ u^2+φ r*φ u^3)*h.h₃ +
      φ s*φ u^3*h.h₄
  · linear_combination φ t^4*h.h₀ +
      4*φ t^3*φ u*h.h₁ +
      6*φ t^2*φ u^2*h.h₂ +
      4*φ t*φ u^3*h.h₃ +
      φ u^4*h.h₄

end FiniteHilbert.TerminalQuartic
