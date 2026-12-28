import FiniteHilbert.PlaneArcs

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

theorem affine_frame {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℂ) :
    InvertibleMap (fun v : V ↦ (a*v.1+c*v.2.2,b*v.2.1+d*v.2.2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff] at h ⊢
  obtain ⟨u,w,rfl⟩ := h
  simp [ha,hb] at u w
  exact ⟨u,w,rfl⟩

theorem factors_frame {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) :
    InvertibleMap (fun v : V ↦
      (a*v.1+b*v.2.1+c*v.2.2,a*v.1-b*v.2.1-c*v.2.2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff] at h ⊢
  obtain ⟨u,w,rfl⟩ := h
  exact ⟨(mul_eq_zero.mp (show a*x=0 by linear_combination u/2+w/2)).resolve_left ha,
    (mul_eq_zero.mp (show b*y=0 by linear_combination u/2-w/2)).resolve_left hb,rfl⟩

theorem cusp_frame {s : ℂ} (hs : s ≠ 0) :
    InvertibleMap (fun v : V ↦
      (v.2.2+s*v.1,-v.2.2-2*s*v.1/3,v.2.2-s^2*v.2.1/3)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h ⊢
  obtain ⟨u,v,w⟩ := h
  have hz : z = 0 := by linear_combination -2*u-3*v
  exact ⟨(mul_eq_zero.mp (show s*x=0 by linear_combination u-hz)).resolve_left hs,
    (mul_eq_zero.mp (show s^2*y=0 by linear_combination 3*hz-3*w)).resolve_left
      (pow_ne_zero 2 hs),hz⟩

end FiniteHilbert.TernaryCubic
