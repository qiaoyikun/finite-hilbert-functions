import FiniteHilbert.NineCodes

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open Ternary Ternary.Nine
variable {A : LocalModel} {e s : ℕ} {a b c d l f g j p : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

variable {x y z : A.carrier}

theorem activePres (H : Active A e a c j) (hn : maximal A^(e+1) = ⊥) :
    Pres A e ⟨a,0,c,0,0,0,0,j,1⟩ := by
  obtain ⟨x,y,z,w,h,_,hm,hw,hx,hy,hz,h1,h2,h3,h4,h5⟩ := H
  refine ⟨x,y,z,w,h,hn,Ideal.pow_le_self (by decide : 2 ≠ 0) hm,hw,hx,?_,hz,h1,?_,?_,?_,?_⟩
  · simpa using hy
  · simpa using h2
  · simpa using h3
  · simpa using h4
  simpa using h5

theorem listedS (hj : Bit j) (h : Pres A e ⟨0,0,1,0,0,0,0,j,1⟩) : Almost A e := by
  rcases hj with rfl|rfl
  · exact .inl ⟨5,h⟩
  exact .inl ⟨1,h⟩

theorem listedD (hj : Bit j) (h : Pres A e (double e j)) : Almost A e := by
  rcases hj with rfl|rfl
  · exact .inl ⟨9,h⟩
  exact .inl ⟨4,h⟩

theorem activeZero (H : Active A e 0 c j) (hn : maximal A^(e+1) = ⊥) (he : 3 ≤ e) :
    Almost A e := by
  obtain ⟨t,ht,hc⟩ := scale_bit c (by decide : 0 < 3)
  obtain ⟨J,hj,h⟩ := H.scale he one_ne_zero ht (u := 0) (v := t^3*c)
    (by simp) (by simp)
  rcases hc with hc|hc <;> rw [hc] at h
  · exact .inr ⟨0,0,J,1,activePres h hn⟩
  exact listedS hj (activePres h hn)

/-- On split axes the second cube distinguishes B from S. -/
theorem axes (h : Gen A x y z) (hn : maximal A^(e+1) = ⊥)
    (hx : x*y = 0) (hz : x*z = 0) (hy : y*z = 0) (hj : Bit j) (hc : Bit c)
    (h3 : y^3 = φ c*x^e) (hh : z^2 = φ j*x^e) : Almost A e := by
  have hp : Pres A e ⟨0,0,1,0,0,0,0,j,c⟩ := by
    have hm := Ideal.pow_le_self (by decide : 2 ≠ 0) (Ideal.pow_mem_pow h.mid 2)
    refine ⟨x,y,z,y^2,h,hn,hm,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linear_combination y*h3 + φ c*Ten.top_zero hn (Ideal.pow_mem_pow h.left _) h.mid
    · linear_combination y*hx
    · linear_combination h3
    · linear_combination y*hy
    · simpa using hx
    · simpa using hz
    · simp
    · simpa using hy
    simpa using hh
  rcases hc with rfl|rfl
  · rcases hj with rfl|rfl
    · exact .inl ⟨14,hp⟩
    exact .inl ⟨8,hp⟩
  exact listedS hj hp

set_option maxHeartbeats 550000 in
theorem longMixed (H : Active A e 1 1 j) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (hj : Bit j) : Almost A e := by
  obtain ⟨x,y,z,w,h,_,_,_,hx,hy,_,h1,h2,h3,h4,h5⟩ := H
  simp only [map_one,one_mul] at h1 h3
  have hxy : x^2*y = 0 := by linear_combination x*h1 + hx
  have kill (i : ℕ) (hi : 2 ≤ i) : x^i*y = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add,mul_assoc,hxy,mul_zero]
  have hy3 : y^3 = x^e := by linear_combination y*h3 + hy + kill (e-1) (by omega)
  have hxy2 : x*y^2 = x^e := by linear_combination y*h1+hy
  have hx3 : (x-y)^3 = x^3 + 2*x^e := by linear_combination -3*hxy + 3*hxy2 - hy3
  have hx4 : (x-y)^4 = x^4 := by
    rw [pow_succ,hx3]
    linear_combination -kill 3 (by omega) + 2*Ten.top_zero hn (Ideal.pow_mem_pow h.left _) h.left
      - 2*Ten.top_zero hn (Ideal.pow_mem_pow h.left _) h.mid
  have hp (i : ℕ) (hi : 4 ≤ i) : (x-y)^i = x^i := by
    induction i, hi using Nat.le_induction with
    | base => exact hx4
    | succ i hi ih => rw [pow_succ,ih,mul_sub,kill i (by omega),sub_zero,pow_succ]
  have hg : Gen A (x-y) (y+x^(e-2)) z := by
    have hg : Gen A (x-y) y z := by simpa [sub_eq_add_neg] using h.add (-1)
    exact (Ten.perturb hn hg.swap
      (Ideal.pow_le_pow_right (by omega : 2 ≤ e-2) (Ideal.pow_mem_pow h.left _))).swap
  have hxz : x^(e-2)*z = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ e-2)
    rw [hk,pow_succ,mul_assoc,h2,mul_zero]
  apply axes hg hn _ _ _ hj (.inr rfl)
  · rw [hp _ he,map_one,one_mul,Ten.split_power (by rw [mul_comm,kill (e-2) (by omega)]) 2,
      hy3,← pow_mul]
    have ht := Ideal.pow_mem_pow h.left (e+1)
    rw [hn,Ideal.mem_bot] at ht
    rw [pow_eq_zero_of_le (by omega : e+1 ≤ (e-2)*3) ht,add_zero]
  · rw [hp _ he,h5]
  · have ht : x*x^(e-2) = x^(e-1) := by rw [← pow_succ',show e-2+1 = e-1 by omega]
    linear_combination h1 - h3 + ht - kill (e-2) (by omega)
  · linear_combination h2-h4
  linear_combination h4+hxz

theorem long (H : Active A e a c j) (hn : maximal A^(e+1) = ⊥) (he : 4 ≤ e) :
    Almost A e := by
  obtain ⟨s,t,u,v,hs,ht,hu,hv,h1,h2⟩ := Middle.weights a c
    (show 2*e ≠ (e-1)*3 by omega)
  obtain ⟨J,hj,h⟩ := H.scale (by omega) hs ht h1 h2
  rcases hu with rfl|rfl
  · exact activeZero h hn (by omega)
  rcases hv with rfl|rfl
  · apply listedD hj
    rw [double,if_neg (by omega)]
    exact activePres h hn
  exact longMixed h hn he hj

end FiniteHilbert.Nine
