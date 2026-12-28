import HilbertModality.EightFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

open Binary Binary.Eight Ternary Middle
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

/- We retain the companion's Cubic and remove the two simultaneous
bits by a shear of the tangent coordinates and a translation of y. -/

theorem mon_zero (h : Gen A x y) (hn : maximal A^6 = ⊥) {i j : ℕ}
    (hl : 6 ≤ i+j) : x^i*y^j = 0 := by
  have hh : x^i*y^j ∈ maximal A^(i+j) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) (Ideal.pow_mem_pow h.right _)
  rw [← Ideal.mem_bot,← hn]
  exact Ideal.pow_le_pow_right hl hh

theorem mixed_zero (h : Gen A x y) (hn : maximal A^6 = ⊥) (hy : y^3 ∈ maximal A^4) :
    x^2*y^3 = 0 ∧ x*y^4 = 0 ∧ y^5 = 0 := by
  have hz (u) (hu : u ∈ maximal A^2) : u*y^3 = 0 := by
    rw [← Ideal.mem_bot,← hn,show 6 = 2+4 by decide,pow_add]
    exact Ideal.mul_mem_mul hu hy
  refine ⟨hz _ (Ideal.pow_mem_pow h.left _),?_,?_⟩
  · rw [pow_succ' y 3,← mul_assoc]
    exact hz _ (by rw [pow_two];exact Ideal.mul_mem_mul h.left h.right)
  rw [show 5 = 2+3 by decide,pow_add]
  exact hz _ (Ideal.pow_mem_pow h.right _)

variable {R : Type} [CommRing R] {u v : R}

private theorem move_eq {a b c d : R} (t : R)
    (he : v^3 = a*(u-t*v)^3*v+b*(u-t*v)^4+c*(u-t*v)^4*v+d*(u-t*v)^5)
    (h1 : u^2*v^3 = 0) (h2 : u*v^4 = 0) (h3 : v^5 = 0) :
    v^3 = (a-4*t*b)*u^3*v+b*u^4+3*(-t*a+2*t^2*b)*u^2*v^2+
      (3*t^2*a-4*t^3*b)*u*v^3+(-t^3*a+t^4*b)*v^4+
      (c-5*t*d)*u^4*v+(-4*t*c+10*t^2*d)*u^3*v^2+d*u^5 := by
  linear_combination he+(6*t^2*c-10*t^3*d)*h1+(-4*t^3*c+5*t^4*d)*h2+(t^4*c-t^5*d)*h3

private theorem times {a b c d f g i j : R}
    (he : v^3 = a*u^3*v+b*u^4+c*u^2*v^2+d*u*v^3+f*v^4+g*u^4*v+i*u^3*v^2+j*u^5)
    (h1 : u^2*v^3 = 0) (h2 : u*v^4 = 0) (h3 : v^5 = 0)
    (h4 : u^6 = 0) (h5 : u^5*v = 0) (h6 : u^4*v^2 = 0) :
    u*v^3 = a*u^4*v+b*u^5+c*u^3*v^2 ∧ v^4 = a*u^3*v^2+b*u^4*v := by
  constructor
  · linear_combination u*he + d*h1 + f*h2 + g*h5 + i*h6 + j*h4
  linear_combination v*he + (c+i*u)*h1+d*h2+f*h3+g*h6+j*h5

private theorem shift_eq {a b c d f g i j r s k l : R}
    (he : v^3 = a*u^3*v+b*u^4+c*u^2*v^2+d*u*v^3+f*v^4+g*u^4*v+i*u^3*v^2+j*u^5)
    (h1 : u*v^3 = a*u^4*v+b*u^5+c*u^3*v^2) (h2 : v^4 = a*u^3*v^2+b*u^4*v)
    (h3 : u^6 = 0) (h4 : u^5*v = 0) (hr : 3*r = c)
    (hs : 3*s = i+d*c+f*a) (hk : k = g+d*a+f*b+3*r^2) (hl : l = j+d*b+r*a) :
    (v-(r*u+s*u^2)*u)^3 = a*u^3*(v-(r*u+s*u^2)*u)+b*u^4+k*u^4*(v-(r*u+s*u^2)*u)+l*u^5 := by
  linear_combination he + d*h1 + f*h2 - u^2*v^2*hr - u^3*v^2*hs - u^4*v*hk - u^5*hl +
    (3*s^2*v-(r+s*u)^3+a*s+k*r+k*s*u)*h3 + 6*r*s*h4

theorem cube_mem (h : Gen A x y) (he : y^3 = φ a*x^3*y+φ b*x^4+φ c*x^4*y+φ d*x^5) :
    y^3 ∈ maximal A^4 := by
  have h4 := Ideal.pow_mem_pow h.left 4
  rw [he,mul_assoc (φ a),mul_assoc (φ c)]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ h4))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h4))) (Ideal.mul_mem_left _ _ ?_)
  · rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left _) h.right
  rw [pow_succ x 4]
  exact Ideal.mul_mem_right _ _ h4

set_option maxHeartbeats 500000 in
theorem shear (h : Cubic A a b c d) (hn : maximal A^6 = ⊥) (t : ℂ) :
    ∃ k, Cubic A (a-4*t*b) b k (d+(3*t^2*a-4*t^3*b)*b+(-t*a+2*t^2*b)*(a-4*t*b)) ∧
      (a = 0 → b = 0 → k = c-5*t*d) := by
  obtain ⟨x,y,h,he⟩ := h
  let U := x+φ t*y
  have g : Gen A U y := by simpa [U] using (h.swap.shear (-φ t)).swap
  obtain ⟨h1,h2,h3⟩ := mixed_zero g hn (cube_mem h he)
  obtain ⟨h4,h5⟩ := g.vanish (e := 5) hn
  have h6 : U^4*y^2 = 0 := mon_zero g hn (by decide)
  have h0 := move_eq (u := U) (v := y) (a := φ a) (b := φ b) (c := φ c) (d := φ d)
    (φ t) (by rw [show U-φ t*y=x from add_sub_cancel_right _ _];exact he) h1 h2 h3
  obtain ⟨hu,hv⟩ := times h0 h1 h2 h3 h4 h5 h6
  let r := -t*a+2*t^2*b
  let i := -4*t*c+10*t^2*d
  let D := 3*t^2*a-4*t^3*b
  let E := -t^3*a+t^4*b
  let s := (i+D*(3*r)+E*(a-4*t*b))/3
  let k := c-5*t*d+D*(a-4*t*b)+E*b+3*r^2
  have hs : 3*φ s = φ (i+D*(3*r)+E*(a-4*t*b)) := by
    simpa only [map_mul,map_ofNat] using congrArg φ (show 3*s=i+D*(3*r)+E*(a-4*t*b) by
      unfold s;ring)
  refine ⟨k,⟨_,_,g.shear (φ r*U+φ s*U^2),?_⟩,?_⟩
  · have hp := shift_eq (r := φ r) (s := φ s) (k := φ k) (l := φ (d+D*b+r*(a-4*t*b)))
      h0 hu hv h4 h5 (by simp [r,map_ofNat]) (by rw [hs];simp [i,D,E,r,map_ofNat])
      (by simp [k,D,E,r,map_ofNat]) (by simp [D,r,map_ofNat])
    simpa only [map_mul,map_sub,map_ofNat,D,r] using hp
  rintro rfl rfl
  simp [k,r]

theorem quartic (hn : maximal A^6 = ⊥) (h : Cubic A 0 1 c d) : Cubic A 0 1 0 0 := by
  have hh := h.move hn 0 (-d/3)
  rw [show d+(3*(-d/3)-4*0)*1 = 0 by ring,mul_zero,add_zero] at hh
  obtain ⟨x,y,g,he⟩ := hh
  let k := φ (c/4)
  have hk : 4*k = φ c := by
    simpa only [map_mul,map_ofNat] using congrArg φ (show 4*(c/4) = c by ring)
  have hu : IsUnit (1+k*y) := by
    apply unit_of_close (A := A) isUnit_one
    simpa using (maximal A).neg_mem (Ideal.mul_mem_left _ k g.right)
  refine ⟨_,_,(g.swap.scale hu).swap,?_⟩
  have hz : x^4*y^2 = 0 := mon_zero g hn (by decide)
  simp only [map_zero,map_one,zero_mul,zero_add,one_mul,add_zero] at he ⊢
  linear_combination he - x^4*y*hk - (6*k^2+4*k^3*y+k^4*y^2)*hz

theorem reduce_quartic (hn : maximal A^6 = ⊥) (h : Cubic A a 1 c d) :
    Cubic A 0 1 0 0 := by
  obtain ⟨k,hk,_⟩ := shear h hn (a/4)
  rw [show a-4*(a/4)*1=0 by ring] at hk
  exact quartic hn hk

theorem reduce_linear (hn : maximal A^6 = ⊥) (h : Cubic A 1 0 c d) :
    Cubic A 1 0 0 0 := by
  obtain ⟨k,hk,_⟩ := shear h hn d
  simp only [mul_zero,mul_one,add_zero,sub_zero,add_neg_cancel] at hk
  simpa only [mul_zero,sub_zero,add_zero,mul_one,show k+2*(-k/2)=0 by ring] using
    hk.move hn 0 (-k/2)

theorem reduce_quintic (hn : maximal A^6 = ⊥) (h : Cubic A 0 0 c 1) :
    Cubic A 0 0 0 1 := by
  obtain ⟨k,hk,hk'⟩ := shear h hn (c/5)
  rw [hk' rfl rfl,show c-5*(c/5)*1=0 by ring] at hk
  simpa using hk

end FiniteHilbert.Eight
