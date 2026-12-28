import FiniteHilbert.TernaryRestriction
import FiniteHilbert.SingularSection

/-! The extra point lies over exactly seven of the eight ternary points. -/
noncomputable section
open HilbertModality HilbertModality.Conics FiniteHilbert.Pencils FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

theorem disc_repeated {R : Conics.Pair} {p q r s : ℂ}
    (h : ∀ a b, detAt a b R = (a*p+b*q)^2*(a*r+b*s)) :
    disc R = 0 := by
  have ha : a3 R = 2*p^2*r := by rw [a3,h]; ring
  have hb : b3 R = 2*(p^2*s+2*p*q*r) := by simp only [b3,h]; ring
  have hc : c3 R = 2*(2*p*q*s+q^2*r) := by simp only [c3,h]; ring
  have hd : d3 R = 2*q^2*s := by rw [d3,h]; ring
  rw [disc,ha,hb,hc,hd]
  ring

theorem disc_zero {A : Projection 3 2} (h : Restricts model A) :
    disc (outputFamily (law A)) = 0 := by
  refine zero_of_restriction h (disc_poly.poly outputFamily_poly) ?_
  intro f g
  obtain ⟨p,q,r,s,he⟩ := repeated f g
  exact disc_repeated he

theorem first_excluded : ¬old 0 ≤ point := by
  obtain ⟨A,_,hA,ho⟩ := output_witness 0
  have he : outputFamily (law A) = shape 0 := by
    funext w
    dsimp only [outputFamily]
    rw [law_apply A,Quad.front_left,Quad.back_right,hA w]
  intro h
  have hz := disc_zero ((old_test ho).mp h)
  rw [he] at hz
  exact disc_test.nonzero 0 (by decide) hz

theorem below_iff (i : Fin 8) : old i ≤ point ↔ i ≠ 0 := by
  constructor
  · rintro h rfl
    exact first_excluded h
  intro hi
  have hx : ∀ j : Fin 8, j ≠ 0 → j = 1 ∨ j ∈ Fixed.pencils.below 1 := by decide
  exact le_trans ((old_le i 1).mpr (hx i hi)) second_below

end FiniteHilbert.SingularPencil.FourVariables
