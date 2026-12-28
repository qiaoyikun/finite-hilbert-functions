import HilbertModality.TenFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

namespace Normal
open HilbertModality.Ternary HilbertModality.Ternary.Ten HilbertModality.Middle

variable {A : LocalModel} {n p : ℕ} {b c d l m : ℂ}
local notation "φ" => algebraMap ℂ A.carrier


theorem vanish (hn : maximal A^(n+3+1) = ⊥) {x : A.carrier} (hx : x ∈ maximal A) :
    x^(n+4) = 0 := by
  have h := Ideal.pow_mem_pow hx (n+4)
  rw [hn] at h
  exact h

theorem build_core {x y z : A.carrier}
    (hn : maximal A^(n+3+1) = ⊥) (h : Gen A x y z) (hx : x*z = 0)
    (hy : y^2 ∈ maximal A^3) (hyz : y*z = x^(n+3) + φ c*x^(n+2)*y)
    (hz : z^2 = φ l*x^(n+2)*y) : Core A n x y z := by
  have hR : x^(n+2)*y ∈ maximal A^(n+3) :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left (n+2)) h.mid
  refine ⟨h,hn,hx,hy,?_,?_⟩
  · rw [hyz,mul_assoc]
    exact Submodule.add_mem _ (Ideal.pow_mem_pow h.left _) (Ideal.mul_mem_left _ _ hR)
  rw [hz,mul_assoc]
  exact Ideal.mul_mem_left _ _ hR

/-- At a zero terminal square and d = 1 the correction to c can
be performed while keeping the square exactly zero. -/
theorem clear_c (hn : maximal A^(n+3+1) = ⊥) (h : Square A n (n+4) c 1 l 0) :
    Square A n (n+4) 0 1 l 0 := by
  obtain ⟨x,y,z,g,hx,hy,hyz,hz⟩ := h
  rw [vanish hn g.left] at hy
  simp only [map_zero,map_one,one_mul,zero_mul,zero_add] at hyz hz
  have hc := build_core hn g hx (by rw [hy];exact Submodule.zero_mem _) hyz hz
  let u := c/(n+4:ℂ)
  have ht : (n+4:ℂ)*u = c := by
    have hh : (n+4:ℂ) ≠ 0 := by exact_mod_cast (by omega : n+4 ≠ 0)
    exact mul_div_cancel₀ _ hh
  have hu := congrArg φ ht
  simp only [map_mul,map_add,map_natCast,map_ofNat] at hu
  obtain ⟨v,hv,h₁,h₂,h₃,h₄⟩ := hc.correct (-φ u) (φ u^2-φ u*φ c)
  have hg := (perturb hn (g.add (φ u)).flip.swap hv).swap.flip
  obtain ⟨hX,hR⟩ := hc.change (φ u) 0
  simp only [zero_mul,add_zero] at hX hR
  refine ⟨_,_,_,hg,?_,by rw [vanish hn hg.left,hy],?_,?_⟩
  · linear_combination hx + φ u*hyz + h₁ + φ u*h₂
  · simp only [map_zero,map_one,one_mul,zero_mul,add_zero,hX]
    linear_combination hyz + h₂ - x^(n+2)*y*hu
  simp only [map_zero,zero_mul,zero_add,mul_assoc (φ l),hR]
  linear_combination hz + 2*h₃ + h₄


/-- For d = 1, the two possible terminal squares give a single
isomorphism class. First replace y by y - z/2 plus a high correction.
The preceding shear removes the new mixed coefficient. -/
theorem merge (hn : maximal A^(n+3+1) = ⊥) (h : Square A n (n+3) 0 1 l 0) :
    Square A n (n+4) 0 1 l 0 := by
  obtain ⟨x,y,z,g,hx,hy,hyz,hz⟩ := h
  simp only [map_zero,map_one,one_mul,zero_mul,zero_add] at hyz hz
  have hh : y^2 ∈ maximal A^3 := by
    rw [hy]
    exact Ideal.pow_le_pow_right (by omega : 3 ≤ n+3) (Ideal.pow_mem_pow g.left _)
  have hc := build_core (c := 0) hn g hx hh (by simpa using hyz) hz
  let t := -(1:ℂ)/2
  let r := -(t^2*l)/2
  have ht := congrArg φ (show 1+2*t = 0 by unfold t;ring)
  have hr := congrArg φ (show t*t*l+2*r = 0 by unfold r;ring)
  simp only [map_add,map_zero,map_one,map_pow,map_mul,map_ofNat] at ht hr
  obtain ⟨v,hv,_,h₂,h₃,h₄⟩ := hc.correct (φ r) 0
  have hg := (perturb hn (g.mix (φ t)).swap hv).swap
  have hv' : x^(n+2)*v = 0 := by
    have hh : x^(n+2)*v ∈ maximal A^(n+2+2) := by
      rw [pow_add];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _) hv
    rw [show n+2+2 = n+3+1 by omega,hn] at hh
    exact hh
  have hR : x^(n+2)*(y+φ t*z+v) = x^(n+2)*y := by
    linear_combination φ t*cross hx (n+1) + hv'
  apply clear_c (c := t*l) hn
  refine ⟨_,_,_,hg,hx,?_,?_,?_⟩
  · rw [vanish hn hg.left]
    linear_combination hy + 2*φ t*hyz + (φ t)^2*hz + 2*h₂ + 2*φ t*h₃ + h₄ +
      x^(n+3)*ht + x^(n+2)*y*hr
  · rw [map_one,one_mul,map_mul,mul_assoc _ (x^(n+2)),hR]
    linear_combination hyz + φ t*hz + h₃
  rw [map_zero,zero_mul,zero_add,mul_assoc,hR,← mul_assoc]
  exact hz

end Normal

end FiniteHilbert.Ten
