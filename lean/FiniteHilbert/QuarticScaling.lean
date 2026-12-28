import FiniteHilbert.TerminalQuartic

/-!
# Diagonal changes and polynomial normalization of a quartic

When the first coefficient is nonzero, multiplying both y and z
by that coefficient makes x^4 the chosen basis of the last layer.
This avoids denominators in families.
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace FiniteHilbert.TerminalQuartic

variable {A : LocalModel} {p q : Q} {r s t : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

theorem Has.scale (h : Has A p) (hr : r ≠ 0) (hs : s ≠ 0)
    (ha : r^4*p.a = t*q.a) (hb : r^3*s*p.b = t*q.b)
    (hc : r^2*s^2*p.c = t*q.c) (hd : r*s^3*p.d = t*q.d)
    (he : s^4*p.e = t*q.e) : Has A q := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  have g := ((hg.swap.scale ((isUnit_iff_ne_zero.mpr hr).map φ)).swap.scale
    ((isUnit_iff_ne_zero.mpr hs).map φ))
  refine ⟨_,_,φ t*z,g,?_,?_,?_,?_,?_⟩
  all_goals simp only [mul_pow]
  · have heq := congrArg φ ha
    simp only [map_mul,map_pow] at heq
    linear_combination (φ r)^4*h₀ + z*heq
  · have heq := congrArg φ hb
    simp only [map_mul,map_pow] at heq
    linear_combination (φ r)^3*φ s*h₁ + z*heq
  · have heq := congrArg φ hc
    simp only [map_mul,map_pow] at heq
    linear_combination (φ r)^2*(φ s)^2*h₂ + z*heq
  · have heq := congrArg φ hd
    simp only [map_mul,map_pow] at heq
    linear_combination φ r*(φ s)^3*h₃ + z*heq
  have heq := congrArg φ he
  simp only [map_mul,map_pow] at heq
  linear_combination (φ s)^4*h₄ + z*heq

def Q.unit (q : Q) : Q := ⟨1,q.b,q.a*q.c,q.a^2*q.d,q.a^3*q.e⟩

theorem unit_iff (ha : q.a ≠ 0) : Has A q.unit ↔ Has A q := by
  constructor
  · intro h
    apply h.scale (t := q.a⁻¹) one_ne_zero (inv_ne_zero ha)
    all_goals simp only [Q.unit]; field_simp <;> ring
  intro h
  apply h.scale (t := q.a) one_ne_zero ha
  all_goals simp only [Q.unit]; ring

theorem shear_iff (t : ℂ) : Has A (q.shear t) ↔ Has A q := by
  have he : (q.shear t).shear (-t) = q := by ext <;> simp only [Q.shear] <;> ring
  exact ⟨fun h ↦ he ▸ h.shear (-t),fun h ↦ h.shear _⟩

theorem nonzero_chart (h : q ≠ 0) : ∃ t : ℂ, (q.shear t).a ≠ 0 := by
  by_contra! he
  apply h
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he (-1)
  have h₃ := he 2
  have h₄ := he (-2)
  simp only [Q.shear] at h₀ h₁ h₂ h₃ h₄
  change q = ⟨0,0,0,0,0⟩
  ext <;> simp only
  · linear_combination h₀
  · linear_combination (8*h₁-8*h₂-h₃+h₄)/48
  · linear_combination (-30*h₀+16*h₁+16*h₂-h₃-h₄)/144
  · linear_combination (-2*h₁+2*h₂+h₃-h₄)/48
  linear_combination (6*h₀-4*h₁-4*h₂+h₃+h₄)/24

end FiniteHilbert.TerminalQuartic
