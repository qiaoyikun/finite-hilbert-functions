import FiniteHilbert.NineActive

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open Ternary Ternary.Nine
variable {A : LocalModel} {e s : ℕ} {a b c d l f g j p : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

variable {x y z : A.carrier}

/-- Normalize the length-three z-square without changing the other two axes. -/
theorem rescaleZ (h : Gen A x y z)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3) :
    ∃ j z', Bit j ∧ Gen A x y z' ∧ x*z' = 0 ∧ y*z' = 0 ∧ z'^2 = φ j*x^3 := by
  obtain ⟨r,hr⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hx h3
  obtain ⟨t,ht,hj⟩ := scale_bit r (by decide : 0 < 2)
  have hg := (h.flip.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap.flip
  refine ⟨_,_,hj,hg,?_,?_,?_⟩
  · rw [mul_left_comm,h1,mul_zero]
  · rw [mul_left_comm,h2,mul_zero]
  rw [mul_pow,← hr,map_mul,map_pow,mul_assoc]

theorem shortNil (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3)
    (hv : Bit b) (hy : y^2 = 0) (hb : x^2*y = φ b*x^3) :
    Almost A 3 := by
  obtain ⟨j,z,hj,h,h1,h2,h3⟩ := rescaleZ h hr hx h1 h2 h3
  have zer (w : A.carrier) (hw : w ∈ maximal A^2) : w^2 = 0 := by
    have hh : w*w ∈ maximal A^4 := by
      rw [show 4 = 2+2 by decide,pow_add]
      exact Ideal.mul_mem_mul hw hw
    rw [hn] at hh
    rw [pow_two];exact hh
  have hm : x*y ∈ maximal A^2 := by rw [pow_two];exact Ideal.mul_mem_mul h.left h.mid
  rcases hv with rfl|rfl
  · rw [map_zero,zero_mul] at hb
    have hp : Pres A 3 ⟨1,0,0,0,0,0,0,j,0⟩ := by
      refine ⟨x,y,z,x*y,h,hn,Ideal.pow_le_self (by decide : 2 ≠ 0) hm,zer _ hm,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · linear_combination hb
      · simp only [map_zero,zero_mul];linear_combination x*hy
      · linear_combination y*h1
      · simp
      · simpa using h1
      · simpa using hy
      · simpa using h2
      simpa using h3
    rcases hj with rfl|rfl
    · exact .inl ⟨17,hp⟩
    exact .inl ⟨13,hp⟩
  rw [map_one,one_mul] at hb
  have hg : Gen A x (x-y) z := by
    have hg' := ((h.swap.add (-1)).scale isUnit_one.neg).swap
    simpa [sub_eq_add_neg,add_comm] using hg'
  have hm' := Submodule.sub_mem _ hm (Ideal.pow_mem_pow h.left 2)
  apply listedD hj
  rw [double,if_pos rfl]
  refine ⟨x,x-y,z,x*y-x^2,hg,hn,Ideal.pow_le_self (by decide : 2 ≠ 0) hm',zer _ hm',
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination hb
  · simp only [map_one,one_mul];linear_combination 2*hb-x*hy
  · linear_combination (y-x)*h1
  · simp only [map_neg,map_one];ring
  · simpa using h1
  · simp only [map_neg,map_ofNat,map_one,map_zero,mul_one,zero_mul,add_zero]
    norm_num
    linear_combination hy
  · simp only [map_zero,zero_mul,add_zero];linear_combination h1-h2
  simpa using h3

private theorem shortAxes (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3)
    (hy : x*y = 0) : Almost A 3 := by
  obtain ⟨a,ha⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hx
    (Ideal.pow_mem_pow h.mid 3)
  obtain ⟨t,ht,hb⟩ := scale_bit a (by decide : 0 < 3)
  let Y := φ t*y
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap
  have hY : x*Y = 0 := by unfold Y;linear_combination φ t*hy
  have hZ : Y*z = 0 := by unfold Y;linear_combination φ t*h2
  have eq : Y^3 = φ (t^3*a)*x^3 := by
    unfold Y
    rw [mul_pow,map_mul,map_pow,mul_assoc,ha]
  obtain ⟨j,z,hj,hg,h1,h2,h3⟩ := rescaleZ hg hr hx h1 hZ h3
  exact axes hg hn hY h1 h2 hj hb eq h3

theorem shortSquare (h : Gen A x y z) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) (hx : x^3 ≠ 0)
    (h1 : x*z = 0) (h2 : y*z = 0) (h3 : z^2 ∈ maximal A^3)
    (hy : y^2 = φ a*x^2) : Almost A 3 := by
  obtain ⟨t,ht,ha⟩ := scale_bit a (by decide : 0 < 2)
  let Y := φ t*y
  have hg := (h.swap.scale ((isUnit_iff_ne_zero.mpr ht).map φ)).swap
  have hZ : Y*z = 0 := by unfold Y;linear_combination φ t*h2
  have eq : Y^2 = φ (t^2*a)*x^2 := by
    unfold Y
    rw [mul_pow,map_mul,map_pow,mul_assoc,hy]
  rcases ha with h0|h0
  · rw [h0,map_zero,zero_mul] at eq
    obtain ⟨b,hb⟩ := Binary.proportional hr (Ideal.pow_mem_pow h.left _) hx
      (show x^2*Y ∈ maximal A^3 from Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left 2) hg.mid)
    obtain ⟨s,hs,hv⟩ := scale_bit b (by decide : 0 < 1)
    apply shortNil (hg.swap.scale ((isUnit_iff_ne_zero.mpr hs).map φ)).swap hn hr hx h1
      (by rw [mul_assoc,hZ,mul_zero]) h3 hv
    · rw [mul_pow,eq,mul_zero]
    · rw [pow_one,map_mul,mul_assoc (φ s),hb,mul_left_comm]
  rw [h0,map_one,one_mul] at eq
  have hxy : (x+Y)*(x-Y) = 0 := by linear_combination -eq
  have hp : (x+Y)*z = 0 := by linear_combination h1+hZ
  have hq : (x-Y)*z = 0 := by linear_combination h1-hZ
  by_cases hne : (x+Y)^3 = 0
  · have hn' : (x-Y)^3 ≠ 0 := by
      intro ho
      have hh : (2:A.carrier)^3*x^3 = 0 := by
        rw [← mul_pow,show 2*x = (x+Y)+(x-Y) by ring,Ten.split_power hxy 2,hne,ho,add_zero]
      exact hx (((Binary.unit_two A).pow 3).mul_right_eq_zero.mp hh)
    exact shortAxes (Ten.pair hg).swap hn hr hn' hq hp h3 (by rw [mul_comm,hxy])
  exact shortAxes (Ten.pair hg) hn hr hne hp hq h3 hxy

theorem short (H : Active A 3 a c j) (hn : maximal A^4 = ⊥)
    (hr : finrank ℂ (powerSpace A 3) = 1) : Almost A 3 := by
  by_cases ha : a = 0
  · subst a;exact activeZero H hn (by decide)
  obtain ⟨x,y,z,w,h,hx,_,_,_hw,_hy,_hz,h1,h2,h3,h4,h5⟩ := H
  let t := c/(2*a)
  have ht : 2*φ t*φ a = φ c := by
    rw [← map_ofNat φ 2,← map_mul,← map_mul,show 2*t*a = c by unfold t;field_simp;ring]
  have hg := (h.swap.add (-φ t)).swap
  apply shortSquare hg hn hr hx h2 (by linear_combination h4-φ t*h2)
    (by rw [h5];exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h.left _)) (a := a+t^2)
  rw [map_add,map_pow]
  change y^2 = φ c*w+φ a*x^2 at h3
  linear_combination h3 - 2*φ t*h1 - w*ht

end FiniteHilbert.Nine
