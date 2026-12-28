import FiniteHilbert.NineCodes

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open Ternary Ternary.Nine
variable {A : LocalModel} {e s : ℕ} {a b c d l f g j p : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

/- The last rescalings in HilbertModality.NinePassive are refined to record
which of the fourteen labels occurred. We keep its change-of-basis lemmas. -/

set_option maxHeartbeats 650000 in
theorem presPassive (H : Passive A e a b c d l f g j) :
    Pres A e ⟨a,b,c,d,l,f,g,j,0⟩ := by
  obtain ⟨x,y,z,w,h,hn,hl,hw,hx,hy,hz,r,s,h1,h2,h3,h4,h5⟩ := H
  have hw2 : w^2 = 0 := by
    obtain ⟨u,v,t,hu⟩ := h.write _ hw
    linear_combination -w*hu + u*hx + v*hy + t*hz
  let P := x^(e-1)
  have hP : P ∈ maximal A^(e-1) := Ideal.pow_mem_pow h.left _
  have hp := Ideal.pow_le_pow_right (by omega : 2 ≤ e-1) hP
  have px : P*x = x^e := by unfold P;rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have pw : P*w = 0 := by
    unfold P
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ e-1)
    rw [hk,pow_succ,mul_assoc,hx,mul_zero]
  have kill {v} {a r : ℂ} (he : x*v = φ a*w+φ r*x^e) : P*v = 0 := by
    have hv := Ten.top_zero hn (Ideal.pow_mem_pow h.left _) h.left
    have hh : x^2*v = 0 := by linear_combination x*he + φ a*hx + φ r*hv
    unfold P
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ e-1)
    rw [hk,pow_add,mul_assoc,hh,mul_zero]
  have py := kill h1
  have pz := kill h2
  have pp : P^2 = 0 := by
    have ht : P*P ∈ maximal A^(e-1+2) := by rw [pow_add];exact Ideal.mul_mem_mul hP hp
    rw [show e-1+2 = e+1 by omega,hn] at ht
    rw [pow_two];exact ht
  have hh := (Ten.perturb hn h.swap (Ideal.mul_mem_left _ (-φ r) hp)).swap
  have hh' := (Ten.perturb hn hh.flip.swap (Ideal.mul_mem_left _ (-φ s) hp)).swap.flip
  refine ⟨_,_,_,w,hh',hn,hw,hw2,hx,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [map_zero,zero_mul];linear_combination hy - φ r*pw
  · linear_combination hz - φ s*pw
  · linear_combination h1 - φ r*px
  · linear_combination h2 - φ s*px
  · simp only [mul_zero,map_zero,zero_mul,add_zero]
    linear_combination h3 - 2*φ r*py + (φ r)^2*pp
  · linear_combination h4 - φ r*pz - φ s*py + φ r*φ s*pp
  · linear_combination h5 - 2*φ s*pz + (φ s)^2*pp

theorem finishC (H : Passive A e a 0 0 0 0 f g j)
    (ht : (Bit f ∧ g = 0 ∧ Bit j) ∨ (f = 0 ∧ g = 1 ∧ j = 0)) : Almost A e := by
  obtain ⟨t,ht',ha⟩ := quotient_bit a (by decide : 0 < 1)
  rw [pow_one] at ha
  have hh : Passive A e (a/t) 0 0 0 0 f g j := by
    simpa using H.rescale one_ne_zero one_ne_zero ht'
  rcases ha with h|h <;> rw [h] at hh
  · exact .inr ⟨f,g,j,0,presPassive hh⟩
  left
  rcases ht with ⟨hf,rfl,hj⟩|⟨rfl,rfl,rfl⟩
  · rcases hf with rfl|rfl <;> rcases hj with rfl|rfl
    · exact ⟨17,presPassive hh⟩
    · exact ⟨13,presPassive hh⟩
    · exact ⟨16,presPassive hh⟩
    exact ⟨11,presPassive hh⟩
  exact ⟨15,presPassive hh⟩

theorem finishAB (H : Passive A e a b 1 0 0 f g j) (hb : Bit b)
    (ht : (g = 0 ∧ Bit j) ∨ (g = 1 ∧ j = 0)) : Almost A e := by
  have h : Passive A e 0 b 1 0 0 0 g j := by simpa using (H.move (-a)).shift f
  left
  rcases hb with rfl|rfl <;> rcases ht with ⟨rfl,hj⟩|⟨rfl,rfl⟩
  · rcases hj with rfl|rfl
    · exact ⟨14,presPassive h⟩
    exact ⟨8,presPassive h⟩
  · exact ⟨12,presPassive h⟩
  · rcases hj with rfl|rfl
    · exact ⟨10,presPassive h⟩
    exact ⟨3,presPassive h⟩
  exact ⟨7,presPassive h⟩

theorem finishR (H : Passive A e 0 0 0 1 0 f 0 j) (hf : Bit f) (hj : Bit j) :
    Almost A e := by
  left
  rcases hf with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨6,presPassive H⟩
  · exact ⟨2,presPassive H.flip⟩
  · exact ⟨2,presPassive H⟩
  exact ⟨0,presPassive H⟩

theorem nullSecond (H : Passive A e a 0 0 0 0 f g j) : Almost A e := by
  have diag {a f j} (H : Passive A e a 0 0 0 0 f 0 j) : Almost A e := by
    obtain ⟨u,hu,hf⟩ := scale_bit f (by decide : 0 < 2)
    obtain ⟨v,hv,hj⟩ := scale_bit j (by decide : 0 < 2)
    apply finishC (a := u*a) _ (.inl ⟨hf,rfl,hj⟩)
    simpa using H.rescale hu hv one_ne_zero
  by_cases hj : j = 0
  · subst j
    by_cases hg : g = 0
    · subst g
      exact diag H
    have h := H.mix (-f/(2*g))
    rw [show f+2*(-f/(2*g))*g = 0 by field_simp;ring] at h
    simp only [mul_zero,add_zero] at h
    apply finishC (a := a) _ (.inr ⟨rfl,rfl,rfl⟩)
    simpa [inv_mul_cancel₀ hg] using h.rescale one_ne_zero (inv_ne_zero hg) one_ne_zero
  have h := H.mix (-g/j)
  rw [div_mul_cancel₀ _ hj,add_neg_cancel] at h
  simp only [mul_zero,add_zero] at h
  exact diag h

theorem nullFirst (H : Passive A e a b 0 0 0 f g j) : Almost A e := by
  by_cases hb : b = 0
  · subst b
    exact nullSecond H
  have h := H.mix (-a/b)
  rw [div_mul_cancel₀ _ hb,add_neg_cancel] at h
  simp only [mul_zero,add_zero] at h
  exact nullSecond h.flip

theorem rankOne (H : Passive A e a b 1 0 0 f g j) : Almost A e := by
  by_cases hj : j = 0
  · subst j
    by_cases hg : g = 0
    · subst g
      obtain ⟨u,hu,hb⟩ := quotient_bit b (by decide : 0 < 2)
      have h := H.rescale hu one_ne_zero (pow_ne_zero 2 hu)
      simp [div_self (pow_ne_zero 2 hu)] at h
      exact finishAB h hb (.inl ⟨rfl,.inl rfl⟩)
    obtain ⟨u,hu,hb⟩ := quotient_bit (b/g) (by decide : 0 < 3)
    let v := (u*g)⁻¹
    have hv : v ≠ 0 := inv_ne_zero (mul_ne_zero hu hg)
    have h := H.rescale hu hv (pow_ne_zero 2 hu)
    rw [show v*b/u^2 = b/g/u^3 by unfold v;field_simp;left;ring,
      show u*v*g = 1 by unfold v;field_simp] at h
    simp [div_self (pow_ne_zero 2 hu)] at h
    exact finishAB h hb (.inr ⟨rfl,rfl⟩)
  have h := H.mix (-g/j)
  rw [div_mul_cancel₀ _ hj,add_neg_cancel] at h
  simp only [mul_zero,add_zero] at h
  obtain ⟨v,hv,hj'⟩ := scale_bit j (by decide : 0 < 2)
  obtain ⟨u,hu,hb⟩ := quotient_bit (v*b) (by decide : 0 < 2)
  have hh := h.rescale hu hv (pow_ne_zero 2 hu)
  simp [div_self (pow_ne_zero 2 hu)] at hh
  exact finishAB hh hb (.inl ⟨rfl,hj'⟩)

theorem reduceHyperbolic (H : Passive A e a b 0 d 0 f g j) (hd : d ≠ 0) : Almost A e := by
  have h := ((H.move (-b/d)).flip.move (-a/d)).flip.shift (g/d)
  simp [div_mul_cancel₀ _ hd] at h
  obtain ⟨u,hu,hf⟩ := scale_bit f (by decide : 0 < 2)
  obtain ⟨v,hv,hj⟩ := scale_bit j (by decide : 0 < 2)
  have he := mul_ne_zero (mul_ne_zero hu hv) hd
  refine finishR ?_ hf hj
  simpa [div_self he] using h.rescale hu hv he

-- A transverse quadratic form can be zero, rank one or reduceHyperbolic.

theorem reduceDiagonal (H : Passive A e a b c 0 l f g j) (hl : l ≠ 0) : Almost A e := by
  by_cases hc : c = 0
  · subst c
    have h := H.flip.rescale one_ne_zero one_ne_zero hl
    simp [div_self hl] at h
    exact rankOne h
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-c/l) (by decide : 0 < 2)
  have ht' : t ≠ 0 := by
    intro h
    exact div_ne_zero (neg_ne_zero.mpr hc) hl (ht.symm.trans (by rw [h];norm_num))
  have he : c+t^2*l = 0 := by rw [ht,div_mul_cancel₀ _ hl,add_neg_cancel]
  have h := H.mix t
  simp only [mul_zero,add_zero,zero_add,he] at h
  have hd := mul_ne_zero ht' hl
  have h' := (h.flip.mix (-l/(2*(t*l)))).flip
  rw [show l + 2*(-l/(2*(t*l)))*(t*l) = 0 by field_simp;ring] at h'
  simp only [mul_zero,add_zero,zero_add] at h'
  exact reduceHyperbolic h' hd

theorem passive (H : Passive A e a b c d l f g j) : Almost A e := by
  have diag {a b c d l f g j} (h : Passive A e a b c d l f g j) (hl : l ≠ 0) :
      Almost A e := by
    have hh := h.mix (-d/l)
    rw [div_mul_cancel₀ _ hl,add_neg_cancel] at hh
    exact reduceDiagonal hh hl
  by_cases hl : l = 0
  · subst l
    by_cases hc : c = 0
    · subst c
      by_cases hd : d = 0
      · subst d;exact nullFirst H
      exact reduceHyperbolic H hd
    exact diag H.flip hc
  exact diag H hl

end FiniteHilbert.Nine
