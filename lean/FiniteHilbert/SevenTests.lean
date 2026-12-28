import FiniteHilbert.SevenLift

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

structure Flags where
  rank : Prop
  tangent : Prop
  soc : Prop
  mixed : Prop
  cubic : Prop
  aligned : Prop
  zero : Prop
  deep : Prop

def Flags.implies (P Q : Flags) : Prop :=
  (P.rank → Q.rank) ∧ (P.tangent → Q.tangent) ∧ (P.soc → Q.soc) ∧
  (P.mixed → Q.mixed) ∧ (P.cubic → Q.cubic) ∧ (P.aligned → Q.aligned) ∧
  (P.zero → Q.zero) ∧ (P.deep → Q.deep)

def flags (e : ℕ) (D : Data) : Flags :=
  ⟨D.a*D.c = D.b^2, D.c = 0, D.d = 0,
    D.d = 0 ∧ D.c*D.v = D.b*D.w,
    D.d = 0 ∧ D.c = 0 ∧ D.w = 0,
    D.d = 0 ∧ D.a*D.c = D.b^2 ∧ D.c*D.v = D.b*D.w ∧ D.a*D.w = D.b*D.v,
    D.d = 0 ∧ D.b = 0 ∧ D.c = 0 ∧ D.v = 0 ∧ D.w = 0,
    7 ≤ e ∧ D.b = 0 ∧ D.c = 0 ∧ D.w = 0⟩

namespace From

variable {D : Data} {S : Sample} (h : From D S)

include h

theorem rank (ha : D.a*D.c = D.b^2) : S.a*S.c = S.b^2 := by
  obtain ⟨p,q,t,r,u,v,h1,h2,h3,_⟩ := h
  rw [h1,h2,h3]
  linear_combination r^2*t^4*p^2*ha

theorem tangent (hc : D.c = 0) : S.c = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩ := h
  rw [h3,hc,mul_zero]

theorem mixed (hd : D.d = 0) (hh : D.c*D.v = D.b*D.w) : S.c*S.v = S.b*S.w := by
  obtain ⟨p,q,t,r,u,v,_,h2,h3,h4⟩ := h
  rw [h2,h3,(h4 hd).1,(h4 hd).2]
  linear_combination r*t^5*p*v*hh

theorem cubic (hd : D.d = 0) (hc : D.c = 0) (hw : D.w = 0) : S.w = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h4⟩ := h
  simp [(h4 hd).2,hc,hw]

theorem aligned (hd : D.d = 0) (hr : D.a*D.c = D.b^2)
    (hm : D.c*D.v = D.b*D.w) (ha : D.a*D.w = D.b*D.v) :
    S.a*S.w = S.b*S.v := by
  obtain ⟨p,q,t,r,u,v,h1,h2,_,h4⟩ := h
  rw [h1,h2,(h4 hd).1,(h4 hd).2]
  linear_combination r*t^4*(p^2*u*hr+p^2*v*ha-p*q*v*hm)

theorem zero (hd : D.d = 0) (hb : D.b = 0) (hc : D.c = 0) (hv : D.v = 0)
    (hw : D.w = 0) : S.v = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h4⟩ := h
  simp [(h4 hd).1,hb,hc,hv,hw]

end From

variable {e m : ℕ} (B : BasisAt e m) {D E : Data}

theorem necessary_flags (he : 5 ≤ e) (hD : Valid D) (hE : Valid E)
    (h : Degenerates (law B D) (law B E)) : (flags e D).implies (flags e E) := by
  obtain ⟨S,hS,hE',hl⟩ := lift_sample B he hD hE
  have hr (ha : D.a*D.c = D.b^2) : E.a*E.c = E.b^2 := by
    have hh := h.zero ((hS.a.mul hS.c).sub (hS.b.pow 2))
      (fun z hz ↦ sub_eq_zero.mpr ((hl z hz).rank ha))
    rw [hE'] at hh
    exact sub_eq_zero.mp hh
  have ht (hc : D.c = 0) : E.c = 0 := by
    have hh := h.zero hS.c (fun z hz ↦ (hl z hz).tangent hc)
    rw [hE'] at hh
    exact hh
  have hs := socle B he hD hE h
  have hm (hd : D.d = 0) (ha : D.c*D.v = D.b*D.w) : E.c*E.v = E.b*E.w := by
    have hh := h.zero ((hS.c.mul hS.v).sub (hS.b.mul hS.w))
      (fun z hz ↦ sub_eq_zero.mpr ((hl z hz).mixed hd ha))
    rw [hE'] at hh
    exact sub_eq_zero.mp hh
  have hw (hd : D.d = 0) (hc : D.c = 0) (hw : D.w = 0) : E.w = 0 := by
    have hh := h.zero hS.w (fun z hz ↦ (hl z hz).cubic hd hc hw)
    rw [hE'] at hh
    exact hh
  have hb (hb : D.b = 0) (hc : D.c = 0) : E.b = 0 := by
    have hh := hr (by simp [hb,hc])
    rw [ht hc,mul_zero] at hh
    exact pow_eq_zero hh.symm
  refine ⟨hr,ht,hs,fun ⟨d,a⟩ ↦ ⟨hs d,hm d a⟩,fun ⟨d,c,w⟩ ↦ ⟨hs d,ht c,hw d c w⟩,?_,?_,?_⟩
  · rintro ⟨d,r,m,a⟩
    refine ⟨hs d,hr r,hm d m,?_⟩
    have hh := h.zero ((hS.a.mul hS.w).sub (hS.b.mul hS.v))
      (fun z hz ↦ sub_eq_zero.mpr ((hl z hz).aligned d r m a))
    rw [hE'] at hh
    exact sub_eq_zero.mp hh
  · rintro ⟨d,b,c,v,w⟩
    refine ⟨hs d,hb b c,ht c,?_,hw d c w⟩
    have hh := h.zero hS.v (fun z hz ↦ (hl z hz).zero d b c v w)
    rw [hE'] at hh
    exact hh
  rintro ⟨h7,b,c,w⟩
  exact ⟨h7,hb b c,ht c,last_transfer B h7 hD hE h b c w⟩

end FiniteHilbert.Seven
