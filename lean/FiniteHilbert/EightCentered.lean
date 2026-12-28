import FiniteHilbert.EightRelation

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

variable {e m : ℕ} (B : Frame e m) {D E : Coeff} {u v : Vec m}

def Det (u v : Vec m) := C B 1 0 u*C B 0 1 v-C B 1 0 v*C B 0 1 u

structure Normal (B : Frame e m) (D E : Coeff) (u v : Vec m) : Prop where
  rel : relation (law B D) u v E
  x : C B 1 0 u ≠ 0
  y : C B 0 1 v ≠ 0
  zero : C B 1 0 v = 0

theorem center_rel (he : 3 ≤ e) (h : relation (law B D) u v E)
    (hd : Det B u v ≠ 0) (hD : Marked D) :
    ∃ t, Normal B D (center E t) u (v - t • u) := by
  have hx : C B 1 0 u ≠ 0 := by
    intro hz
    have hh := congrArg (C B 3 0) h
    simp only [rhs,map_add,map_smul,smul_eq_mul,C30 B D he,C10 B D he,C20 B D he,C01 B D he,C02 B D he,
    zero_mul,mul_zero,add_zero,zero_add,hz,hD.2] at hh
    have hv : C B 1 0 v = 0 := by
      exact pow_eq_zero (show C B 1 0 v ^ 3 = 0 by rw [pow_succ',pow_two];exact hh)
    exact hd (by simp [Det,hz,hv])
  let t := C B 1 0 v / C B 1 0 u
  have ht : t * C B 1 0 u = C B 1 0 v := div_mul_cancel₀ _ hx
  refine ⟨t,recenter B D h t,hx,?_,by rw [map_sub,map_smul,smul_eq_mul,ht,sub_self]⟩
  rw [map_sub,map_smul,smul_eq_mul]
  intro hh
  apply hd
  unfold Det
  linear_combination C B 1 0 u * hh + C B 0 1 u * ht

namespace Normal

variable {B} (h : Normal B D E u v)
include h

theorem leading (he : 3 ≤ e) (hD : Marked D) : Marked E := by
  have hr : E.r = 0 := by
    have hh := congrArg (C B 3 0) h.rel
    simp only [rhs,map_add,map_smul,smul_eq_mul,C30 B D he,C10 B D he,C20 B D he,C01 B D he,C02 B D he,
    zero_mul,mul_zero,add_zero,zero_add,h.zero,hD.2] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (by simp [h.x])
  have hh := congrArg (C B 2 1) h.rel
  simp only [rhs,map_add,map_smul,smul_eq_mul,C21 B D he,C01 B D he,C20 B D he,C10 B D he,C11 B D he,C02 B D he,
    zero_mul,mul_zero,add_zero,zero_add,h.zero,hD.1,hr] at hh
  exact ⟨(mul_eq_zero.mp hh.symm).resolve_right (by simp [h.x,h.y]),hr⟩

def factor (B : Frame e m) (E : Coeff) (u v : Vec m) :=
  (C B 0 1 v)^3 - E.p*C B 0 1 u*(C B 0 1 v)^2

theorem p (he : 3 ≤ e) (hD : Marked D) :
    factor B E u v*D.p = E.p*C B 1 0 u*(C B 0 1 v)^2 := by
  obtain ⟨hq,hr⟩ := h.leading he hD
  have hh := congrArg (C B 1 2) h.rel
  simp only [rhs,map_add,map_smul,smul_eq_mul,C12 B D he,C01 B D he,C10 B D he,C11 B D he,C02 B D he,
    zero_mul,mul_zero,add_zero,zero_add,h.zero,hq,hr] at hh
  unfold factor
  linear_combination hh

theorem triple (he : 3 ≤ e) (hD : Marked D) (hp : D.p = 0) : E.p = 0 := by
  have hh := h.p he hD
  rw [hp,mul_zero,mul_assoc] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (by simp [h.x,h.y])

theorem flat (he : 4 ≤ e) (hD : Flat D) : Flat E := by
  have h3 : 3 ≤ e := by omega
  obtain ⟨hq,hr⟩ := h.leading h3 hD.1
  have hh := congrArg (C B 4 0) h.rel
  simp only [rhs,map_add,map_smul,smul_eq_mul,C30 B D h3,C10 B D h3,C01 B D h3,C02 B D h3,C20 B D h3,
    zero_mul,mul_zero,add_zero,zero_add,C40 B D he hD,h.zero,hD.1.2,hD.2,hq,hr] at hh
  exact ⟨⟨hq,hr⟩,(mul_eq_zero.mp hh.symm).resolve_right (by simp [h.x])⟩

theorem b (he : 4 ≤ e) (hD : Flat D) :
    factor B E u v*D.b = 2*E.p*C B 1 0 u*C B 0 1 v*C B 2 0 v +
      E.b*(C B 1 0 u)^3*C B 0 1 v := by
  have h3 : 3 ≤ e := by omega
  obtain ⟨⟨hq,hr⟩,ha⟩ := h.flat he hD
  have hh := congrArg (C B 3 1) h.rel
  simp only [rhs,map_add,map_smul,smul_eq_mul,C30 B D h3,C21 B D h3,C10 B D h3,C01 B D h3,C11 B D h3,C02 B D h3,C20 B D h3,
    zero_mul,mul_zero,add_zero,zero_add,C31 B D he hD,h.zero,hD.1.1,hD.1.2,hq,hr,ha] at hh
  unfold factor
  linear_combination hh

theorem c (he : 5 ≤ e) (hD : Flat D) :
    factor B E u v*D.c = E.p*C B 1 0 u*(C B 2 0 v)^2 +
      E.b*(C B 1 0 u)^3*C B 2 0 v + E.c*(C B 1 0 u)^5 := by
  have h3 : 3 ≤ e := by omega
  have h4 : 4 ≤ e := by omega
  obtain ⟨⟨hq,hr⟩,ha⟩ := h.flat h4 hD
  have hh := congrArg (C B 5 0) h.rel
  simp only [rhs,map_add,map_smul,smul_eq_mul,C30 B D h3,C10 B D h3,C01 B D h3,C02 B D h3,C20 B D h3,
    zero_mul,mul_zero,add_zero,zero_add,C50 B D he hD,C40 B D h4 hD,h.zero,hD.1.2,hD.2,hq,hr,ha] at hh
  unfold factor
  linear_combination hh

theorem b_zero (he : 4 ≤ e) (hD : Flat D) (hp : D.p = 0) (hb : D.b = 0) :
    E.b = 0 := by
  have hh := h.b he hD
  rw [hb,h.triple (by omega) hD.1 hp] at hh
  simpa [h.x,h.y] using hh.symm

theorem c_zero (he : 5 ≤ e) (hD : Flat D) (hp : D.p = 0) (hb : D.b = 0) (hc : D.c = 0) :
    E.c = 0 := by
  have hh := h.c he hD
  rw [hc,h.triple (by omega) hD.1 hp,h.b_zero (by omega) hD hp hb] at hh
  simpa [h.x,h.y] using hh.symm

theorem discr (he : 5 ≤ e) (hD : Flat D) (hd : D.b^2 = 4*D.p*D.c) :
    E.b^2 = 4*E.p*E.c := by
  have hh : (factor B E u v*D.b)^2 = 4*(factor B E u v*D.p)*(factor B E u v*D.c) := by
    rw [mul_pow,hd]
    ring
  rw [h.p (by omega) hD.1,h.b (by omega) hD,h.c he hD] at hh
  apply mul_left_cancel₀ (show (C B 1 0 u)^6*(C B 0 1 v)^2 ≠ 0 by simp [h.x,h.y])
  linear_combination hh

theorem last (he : 5 ≤ e) (hD : PureCube D) : E.k^2+3*E.d = 0 := by
  have h3 : 3 ≤ e := by omega
  have h4 : 4 ≤ e := by omega
  obtain ⟨hd,hp,hb,hk,hc,hD',hj⟩ := hD
  obtain ⟨⟨hq,hr⟩,ha⟩ := h.flat h4 hd
  have hp' := h.triple h3 hd.1 hp
  have hb' := h.b_zero h4 hd hp hb
  have hc' := h.c_zero he hd hp hb hc
  have hd' : PureCube D := ⟨hd,hp,hb,hk,hc,hD',hj⟩
  have he1 : 3*C B 2 0 v = E.k*(C B 1 0 u)^2 := by
    have hh := congrArg (C B 2 2) h.rel
    simp only [rhs,map_add,map_smul,smul_eq_mul,C12 B D h3,C21 B D h3,C10 B D h3,C01 B D h3,C11 B D h3,C02 B D h3,C20 B D h3,
    zero_mul,mul_zero,add_zero,zero_add,C22 B D h4 hd',h.zero,hd.1.1,hd.1.2,hd.2,hp,hb,hk,hq,hr,ha,hp',hb',hc'] at hh
    apply mul_left_cancel₀ (show (C B 0 1 v)^2 ≠ 0 by simp [h.y])
    linear_combination hh
  have he2 : 3*(C B 2 0 v)^2 = 2*E.k*(C B 1 0 u)^2*C B 2 0 v + E.d*(C B 1 0 u)^4 := by
    have hh := congrArg (C B 4 1) h.rel
    simp only [rhs,map_add,map_smul,smul_eq_mul,C30 B D h3,C21 B D h3,C10 B D h3,C01 B D h3,C11 B D h3,C02 B D h3,C20 B D h3,
    zero_mul,mul_zero,add_zero,zero_add,C41 B D he hd',C40 B D h4 hd,C31 B D h4 hd,h.zero,hd.1.1,hd.1.2,hd.2,hp,hb,hk,hD',hq,hr,ha,hp',hb',hc'] at hh
    apply mul_left_cancel₀ h.y
    linear_combination hh
  apply mul_left_cancel₀ (show (C B 1 0 u)^4 ≠ 0 by simp [h.x])
  linear_combination (3*C B 2 0 v-E.k*(C B 1 0 u)^2)*he1-3*he2

end Normal

end FiniteHilbert.Eight
