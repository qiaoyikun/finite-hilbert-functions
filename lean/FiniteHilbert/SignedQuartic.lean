import FiniteHilbert.QuarticInvariants

/-!
# The signed quartic of a binary cubic pencil

If the four cubic products have columns v₀ to v₃, the quartic has
binomial coefficients p₀₁, p₀₂/2, (p₀₃ + 3p₁₂)/6, p₁₃/2, p₂₃,
where pᵢⱼ is the corresponding minor. The additional coordinate
(p₀₃ - 3p₁₂)/6 retains the sign lost by projectivizing the quartic.
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

abbrev H : HF := [1,2,3,2]

@[ext] structure Point where
  form : Q
  sign : ℂ

def Point.valid (p : Point) := p.form ≠ 0 ∧ p.form.I = 3*p.sign^2

def Point.change (p : Point) (a b c d l : ℂ) : Point :=
  ⟨(p.form.change a b c d).times l,(a*d-b*c)^2*p.sign*l⟩

def Point.swap (p : Point) : Point := ⟨p.form.swap,p.sign⟩
def Point.shear (p : Point) (s : ℂ) : Point := ⟨p.form.shear s,p.sign⟩
def Point.unit (p : Point) : Point :=
  ⟨⟨1,p.form.b,p.form.a*p.form.c,p.form.a^2*p.form.d,p.form.a^3*p.form.e⟩,p.form.a*p.sign⟩

theorem Point.change_I (p : Point) (a b c d l : ℂ) :
    (p.change a b c d l).form.I = ((a*d-b*c)^2*l)^2*p.form.I := by
  rw [change,Q.I_times,Q.I_change]
  ring

theorem Point.change_J (p : Point) (a b c d l : ℂ) :
    (p.change a b c d l).form.J = ((a*d-b*c)^2*l)^3*p.form.J := by
  rw [change,Q.J_times,Q.J_change]
  ring

theorem Point.change_sign (p : Point) (a b c d l : ℂ) :
    (p.change a b c d l).sign = ((a*d-b*c)^2*l)*p.sign := by
  simp only [change]
  ring

theorem Point.swap_eq (p : Point) : p.change 0 1 1 0 1 = p.swap := by
  ext <;> simp [change,swap,Q.swap,Q.change,Q.times]

theorem Point.shear_eq (p : Point) (s : ℂ) : p.change 1 s 0 1 1 = p.shear s := by
  ext <;> simp [change,shear,Q.shear,Q.change,Q.times]

theorem Point.unit_eq (p : Point) (ha : p.form.a ≠ 0) :
    p.change 1 0 0 p.form.a p.form.a⁻¹ = p.unit := by
  ext <;> simp [change,unit,Q.change,Q.times] <;> field_simp <;> ring

end FiniteHilbert.BinaryPencil
