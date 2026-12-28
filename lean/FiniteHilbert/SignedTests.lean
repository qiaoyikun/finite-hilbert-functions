import FiniteHilbert.SignedOrder
import FiniteHilbert.QuarticObstructions

/-!
# Closed polynomial conditions for the signed order
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

structure Poly {m : ℕ} (F : Law m → Point) : Prop where
  form : TerminalQuartic.Poly (fun β ↦ (F β).form)
  sign : PolyOn lawCoordinates (fun β ↦ (F β).sign)

def PolynomialTest (P : Point → ℂ) : Prop :=
  ∀ {m} {F : Law m → Point}, Poly F → PolyOn lawCoordinates (fun β ↦ P (F β))

def Specializes (p q : Point) : Prop :=
  ∀ P : Point → ℂ, PolynomialTest P → (∀ a b c d l, P (p.change a b c d l) = 0) → P q = 0

theorem Specializes.null (h : Specializes p q) (hz : p.sign = 0) : q.sign = 0 :=
  h Point.sign (fun {_ _} f ↦ f.sign) fun _ _ _ _ _ ↦ by rw [Point.change_sign,hz,mul_zero]

theorem Specializes.parameter (h : Specializes p q) (ht : p.form.J + t*p.sign^3 = 0) :
    q.form.J + t*q.sign^3 = 0 := by
  refine h (fun x ↦ x.form.J + t*x.sign^3)
    (fun {_ _} f ↦ (TerminalQuartic.poly_J f.form).add ((PolyOn.const _ t).mul (f.sign.pow 3))) ?_
  intro a b c d l
  simp only [Point.change_J,Point.change_sign]
  linear_combination ((a*d-b*c)^2*l)^3 * ht

theorem Specializes.pure (h : Specializes Vertex.pure.point q) : q.form.swap.minor = 0 := by
  refine h (fun x ↦ x.form.swap.minor)
    (fun {_ _} f ↦ (f.form.e.mul f.form.c).sub (f.form.d.pow 2)) ?_
  intros
  simp only [Vertex.point,Point.change,Q.swap,Q.minor,Q.times,Q.change]
  ring

theorem Specializes.square (h : Specializes p q) (hp : p.form = ⟨0,0,c,0,0⟩) :
    q.form.swap.squareTest = 0 := by
  refine h (fun x ↦ x.form.swap.squareTest) (fun {_ F} f ↦ TerminalQuartic.poly_squareTest
    (F := fun β ↦ (F β).form.swap) ⟨f.form.e,f.form.d,f.form.c,f.form.b,f.form.a⟩) ?_
  intros
  simp only [Point.change,hp,Q.swap,Q.squareTest,Q.times,Q.change]
  ring

theorem Specializes.below (h : Specializes v.point w.point) : w ≤ v := by
  rw [below_iff]
  rcases v with _|_|_|_|(_|t)
  · have h₁ := h.null rfl
    have h₂ := h.pure
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.swap,Q.minor,Below] at h₁ h₂ ⊢
  · have h₁ := h.null rfl
    have h₂ := h.parameter (t := 0) (by simp [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.J,Below] at h₁ h₂ ⊢
  · have h₁ := h.square (c := 1) rfl
    have h₂ := h.parameter (t := 1) (by simp [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.swap,Q.squareTest,Q.J,Below] at h₁ h₂ ⊢
  · have h₁ := h.square (c := -1) rfl
    have h₂ := h.parameter (t := -1) (by norm_num [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.swap,Q.squareTest,Q.J,Below] at h₁ h₂ ⊢
  · have h₁ := h.null rfl
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Below] at h₁ ⊢
  · have h₁ := h.parameter (t := t) (by simp [Vertex.point,Q.J])
    rcases w with _|_|_|_|(_|s) <;> norm_num [Vertex.point,Q.J,Below] at h₁ ⊢
    all_goals
      simp_all
      first | linear_combination h₁ | linear_combination -h₁

end FiniteHilbert.BinaryPencil
