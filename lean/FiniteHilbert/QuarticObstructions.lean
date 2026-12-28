import FiniteHilbert.QuarticTest
import FiniteHilbert.QuarticInvariants
import FiniteHilbert.QuarticVertices

/-!
# Four polynomial tests for the terminal quartic order
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

open Vertex

theorem poly_I : PolynomialTest Q.I := by
  intro m F h
  exact ((h.a.mul h.e).sub (((PolyOn.const _ 4).mul h.b).mul h.d)).add
    ((PolyOn.const _ 3).mul (h.c.pow 2))

theorem poly_J : PolynomialTest Q.J := by
  intro m F h
  exact (((((h.a.mul h.c).mul h.e).add ((((PolyOn.const _ 2).mul h.b).mul h.c).mul h.d)).sub
    (h.a.mul (h.d.pow 2))).sub ((h.b.pow 2).mul h.e)).sub (h.c.pow 3)

theorem poly_minor : PolynomialTest Q.minor := by
  intro m F h
  exact (h.a.mul h.c).sub (h.b.pow 2)

theorem poly_squareTest : PolynomialTest Q.squareTest := by
  intro m F h
  exact (((h.a.pow 2).mul h.d).sub ((((PolyOn.const _ 3).mul h.a).mul h.b).mul h.c)).add
    ((PolyOn.const _ 2).mul (h.b.pow 3))

def Null (q : Q) := q.I = 0 ∧ q.J = 0

def Aligned (p q : Q) := p.I^3*q.J^2 = q.I^3*p.J^2

variable {v w : Vertex}

theorem null_below (h : v.algebra ≤ w.algebra) (hn : Null w.form) : Null v.form := by
  refine ⟨specialize h w.has v.has poly_I ?_,specialize h w.has v.has poly_J ?_⟩
  · intros
    rw [Q.I_times,Q.I_change,hn.1,mul_zero,mul_zero]
  intros
  rw [Q.J_times,Q.J_change,hn.2,mul_zero,mul_zero]

theorem aligned_below (h : v.algebra ≤ w.algebra) : Aligned v.form w.form := by
  let P (q : Q) := q.I^3*w.form.J^2 - w.form.I^3*q.J^2
  have hp : PolynomialTest P := fun {_ _} f ↦
    (((poly_I f).pow 3).mul (.const _ _)).sub ((PolyOn.const _ _).mul ((poly_J f).pow 2))
  refine sub_eq_zero.mp (specialize h w.has v.has hp ?_)
  intro a b c d r
  simp only [P,Q.I_times,Q.J_times,Q.I_change,Q.J_change]
  ring

theorem pure_test (h : v.algebra ≤ pure.algebra) : v.form.swap.minor = 0 := by
  apply specialize h pure.has v.has.swap poly_minor
  intros
  simp only [Vertex.form,Q.minor,Q.times,Q.change]
  ring

theorem double_test (h : v.algebra ≤ double.algebra) : v.form.swap.squareTest = 0 := by
  apply specialize h double.has v.has.swap poly_squareTest
  intros
  simp only [Vertex.form,Q.squareTest,Q.times,Q.change]
  ring

end FiniteHilbert.TerminalQuartic
