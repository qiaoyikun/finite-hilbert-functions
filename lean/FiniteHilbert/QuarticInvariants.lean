import FiniteHilbert.QuarticSubstitution

/-!
# Relative invariants of a binary quartic

Use binomially normalized coordinates. A change of variables
multiplies I and J by the fourth and sixth determinant powers.
The additional polynomials test fourth powers and squared
quadratics in arbitrary coordinates.
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

def Q.I (q : Q) := q.a*q.e - 4*q.b*q.d + 3*q.c^2

def Q.J (q : Q) :=
  q.a*q.c*q.e + 2*q.b*q.c*q.d - q.a*q.d^2 - q.b^2*q.e - q.c^3

def Q.minor (q : Q) := q.a*q.c - q.b^2

def Q.squareTest (q : Q) := q.a^2*q.d - 3*q.a*q.b*q.c + 2*q.b^3

theorem Q.I_times (q : Q) (l : ℂ) : (q.times l).I = l^2*q.I := by
  simp only [I,times]
  ring

theorem Q.J_times (q : Q) (l : ℂ) : (q.times l).J = l^3*q.J := by
  simp only [J,times]
  ring

theorem Q.I_change (q : Q) (a b c d : ℂ) :
    (q.change a b c d).I = (a*d-b*c)^4*q.I := by
  simp only [I,change]
  ring

theorem Q.J_change (q : Q) (a b c d : ℂ) :
    (q.change a b c d).J = (a*d-b*c)^6*q.J := by
  simp only [J,change]
  ring

end FiniteHilbert.TerminalQuartic
