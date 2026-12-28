import FiniteHilbert.ScalarFamily
import HilbertModality.BinaryQuarticTop

/-!
# Presentations of the terminal binary quartic

The five entries are the coefficients of x^4, x³y, x²y², xy³, y^4
in a generator of the socle line m^4. The companion's choice of a
root sets the last entry to zero.
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace FiniteHilbert.TerminalQuartic

abbrev H := Lifting.Short

@[ext] structure Q where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ

instance : Zero Q := ⟨⟨0,0,0,0,0⟩⟩

variable {A : LocalModel} {q : Q}
local notation "φ" => algebraMap ℂ A.carrier

def Has (A : LocalModel) (q : Q) : Prop :=
  ∃ x y z : A.carrier, Gen A x y ∧
    x^4 = algebraMap ℂ A.carrier q.a*z ∧ x^3*y = algebraMap ℂ A.carrier q.b*z ∧
    x^2*y^2 = algebraMap ℂ A.carrier q.c*z ∧
    x*y^3 = algebraMap ℂ A.carrier q.d*z ∧ y^4 = algebraMap ℂ A.carrier q.e*z

theorem with_root (ha : HasHilbert A H) : ∃ a b c d, Has A ⟨a,b,c,d,0⟩ := by
  obtain ⟨x,y,z,a,b,c,d,h⟩ := Lifting.fourth ha
  exact ⟨a,b,c,d,x,y,z,h.gen,h.h₀,h.h₁,h.h₂,h.h₃,by simpa using h.h₄⟩

theorem nonvanishing (ha : HasHilbert A H) {x y : A.carrier} (h : Gen A x y)
    (h₀ : x^4 = 0) (h₁ : x^3*y = 0) (h₂ : x^2*y^2 = 0)
    (h₃ : x*y^3 = 0) (h₄ : y^4 = 0) : False := by
  obtain ⟨u,v,g,hu⟩ := Quartic.fourth h (e := 4) ha.2.2.1 ha.2.1 le_rfl
  obtain ⟨r,s,rfl⟩ := h.write u g.left
  have hz : (r*x+s*y)^4 = 0 := by
    linear_combination r^4*h₀ + 4*r^3*s*h₁ + 6*r^2*s^2*h₂ + 4*r*s^3*h₃ + s^4*h₄
  exact hu (hz.symm ▸ Ideal.zero_mem _)

theorem Has.ne_zero (h : Has A q) (ha : HasHilbert A H) : q ≠ 0 := by
  rintro rfl
  change Has A ⟨0,0,0,0,0⟩ at h
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  exact nonvanishing ha hg (by simpa using h₀) (by simpa using h₁)
    (by simpa using h₂) (by simpa using h₃) (by simpa using h₄)

def Q.swap (q : Q) : Q := ⟨q.e,q.d,q.c,q.b,q.a⟩

def Q.shear (q : Q) (t : ℂ) : Q :=
  ⟨q.a+4*t*q.b+6*t^2*q.c+4*t^3*q.d+t^4*q.e,
    q.b+3*t*q.c+3*t^2*q.d+t^3*q.e,q.c+2*t*q.d+t^2*q.e,q.d+t*q.e,q.e⟩

theorem Has.swap (h : Has A q) : Has A q.swap := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨y,x,z,hg.swap,h₄,(mul_comm _ _).trans h₃,(mul_comm _ _).trans h₂,
    (mul_comm _ _).trans h₁,h₀⟩

theorem Has.shear (h : Has A q) (t : ℂ) : Has A (q.shear t) := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨_,_,z,Lifting.genAdd hg (φ t),?_,?_,?_,?_,h₄⟩
  all_goals simp only [Q.shear,map_add,map_mul,map_pow,map_ofNat]
  · linear_combination h₀ + 4*φ t*h₁ + 6*φ t^2*h₂ + 4*φ t^3*h₃ + φ t^4*h₄
  · linear_combination h₁ + 3*φ t*h₂ + 3*φ t^2*h₃ + φ t^3*h₄
  · linear_combination h₂ + 2*φ t*h₃ + φ t^2*h₄
  linear_combination h₃ + φ t*h₄

end FiniteHilbert.TerminalQuartic
