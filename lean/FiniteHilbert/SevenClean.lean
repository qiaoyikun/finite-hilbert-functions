import FiniteHilbert.SevenModels

/-! Removing redundancies in the companion's binary cubic codes. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

open Binary Ternary
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d q : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

private theorem stable_pow {X : A.carrier} {k n : ℕ}
    (h : X^k = x^k) (hx : x^k*X = x^(k+1)) (hn : k ≤ n) : X^n = x^n := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_succ,ih,pow_add,mul_right_comm,hx,← pow_add,show k+1+m = k+m+1 by omega]

theorem cleanR (h : Binary.Seven.R A e 1 c) (hn : maximal A^(e+1) = ⊥)
    (he : 5 ≤ e) : Binary.Seven.R A e 1 0 := by
  obtain ⟨x,y,g,h1,h2⟩ := h
  let t := φ (-c/3)
  have ht : 3*t = -φ c := by
    simpa only [map_mul,map_ofNat,map_neg] using congrArg φ (show 3*(-c/3) = -c by ring)
  have hu : IsUnit (1+t*x) := by
    apply unit_of_close (A := A) isUnit_one
    simpa using (maximal A).neg_mem (Ideal.mul_mem_left _ t g.left)
  have hy : x*y^3 = x^e := by simpa using Binary.Seven.times g hn he h2
  refine ⟨_,_,g.scale hu,?_,?_⟩
  · linear_combination (1+t*x)*h1
  simp only [map_one,one_mul,map_zero,zero_mul,add_zero] at h2 ⊢
  linear_combination h2 + 3*t*hy + x^e*ht + (3*t^2*y^2+t^3*x*y^2)*h1

theorem cleanD (h : Binary.Seven.D A e 1 0 1) (hn : maximal A^(e+1) = ⊥)
    (he : 5 ≤ e) : Binary.Seven.D A e 1 0 0 := by
  obtain ⟨x,y,g,h1,h2,h3⟩ := h
  simp only [map_one,map_zero,one_mul,zero_mul,zero_add] at h2 h3
  have hx := (g.vanish hn).1
  rw [pow_succ] at hx
  have hz := (g.vanish hn).2
  have hm : x^2*y^2 = 0 := by linear_combination x*h3 + hx
  have hu : x*y^3 = 0 := by linear_combination x*h2 + hx
  have hv : y^4 = 0 := by linear_combination y*h2 + hz
  have h4 : (x-y)^4 = x^4 := by linear_combination -4*h1 + 6*hm - 4*hu + hv
  have hp : (x-y)^e = x^e := stable_pow h4 (by linear_combination -x*h1) (by omega)
  have hg : Gen A (x-y) y := by simpa using (g.swap.shear 1).swap
  refine ⟨_,_,hg,?_,by simpa [hp] using h2,?_⟩
  · linear_combination h1 - 3*hm + 3*hu - hv
  simp only [map_zero,zero_mul,add_zero]
  linear_combination h3-h2

theorem cleanC (h : Binary.Seven.O A e 0 1 0 1) (hn : maximal A^(e+1) = ⊥)
    (he : 5 ≤ e) : Binary.Seven.O A e 0 1 0 0 := by
  obtain ⟨x,y,g,h1,h2,h3,h4⟩ := h
  simp only [map_one,map_zero,one_mul,zero_mul,zero_add] at h1 h3 h4
  have hz := (g.vanish hn).2
  have hv : y^5 = 0 := by linear_combination y*h3 + hz
  have h5 : (x-y^2)^3 = x^3 := by linear_combination -3*y*h1+3*y*h2-y*hv
  have hp : (x-y^2)^e = x^e := stable_pow h5 (by linear_combination -x*y*h1) (by omega)
  have hg : Gen A (x-y^2) y := by simpa only [pow_two] using (g.swap.shear y).swap
  refine ⟨_,_,hg,?_,?_,by simpa [hp] using h3,?_⟩
  · simp only [map_zero,zero_mul];linear_combination h1 - 2*h2 + hv
  · linear_combination h2 - hv
  simp only [map_zero,zero_mul,add_zero]
  linear_combination h4-h3

/-- At last degree five the shear reaches both values of the final cubic. -/
theorem shortD (h : Binary.Seven.D A 5 0 1 0) (hn : maximal A^6 = ⊥) :
    Binary.Seven.D A 5 1 1 0 := by
  obtain ⟨x,y,g,h1,h2,h3⟩ := h
  norm_num at h2 h3
  let t := φ (-(1/9))
  have ht : -9*t = 1 := by
    simpa only [t,map_mul,map_ofNat,map_neg,map_one] using
      congrArg φ (show -9*(-(1/9)) = 1 by norm_num)
  let u := x+t*y
  have gu : Gen A u y := by simpa [u] using (g.swap.shear (-t)).swap
  have gx : Gen A u (y-3*t*u^2) := by
    simpa only [pow_two,mul_assoc] using gu.shear (3*t*u)
  have h4 : u^4 = x^4+6*t^2*x^5 := by
    unfold u
    linear_combination 4*t*h1 + 6*t^2*x*h3 + (4*t^3*x+t^4*y)*h2
  have h5 : u^5 = x^5 := by
    unfold u
    linear_combination (5*t*x+10*t^2*y)*h1 + (10*t^3*x^2+5*t^4*x*y+t^5*y^2)*h2
  have h6 := (gu.vanish hn).1
  have hv : u^3*y = 3*t*u^5 := by
    rw [h5]
    unfold u
    linear_combination h1 + 3*t*x*h3 + (3*t^2*x+t^3*y)*h2
  have h4y : u^4*y = 0 := by linear_combination u*hv + 3*t*h6
  have hv' : u^2*y^2 = u^5 := by
    rw [h5]
    unfold u
    linear_combination x*h3 + (2*t*x+t^2*y)*h2
  have hv'' : u*y^2 = x^4 := by unfold u;linear_combination h3+t*h2
  apply Binary.Seven.D.clean (c := -15*(-(1/9))^2) _ hn (by decide) one_ne_zero
  refine ⟨_,_,gx,?_,?_,?_⟩
  · linear_combination hv
  · rw [map_one,one_mul]
    linear_combination h2-9*t*hv'+27*t^2*h4y-27*t^3*h6+u^5*ht
  rw [map_one,one_mul,map_mul,map_pow,map_neg,map_ofNat,show 5-1 = 4 by decide]
  change u*(y-3*t*u^2)^2 = u^4+(-15*t^2)*u^5
  linear_combination hv'' - 6*t*hv - h4 + 6*t^2*h5

end FiniteHilbert.Seven
