import FiniteHilbert.EightColumns
import FiniteHilbert.EightCentered

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

variable {e m : ℕ} (B : Frame e m) {D E : Coeff} {u v : Vec m}

theorem det_nonzero (he : 3 ≤ e) (hs : Function.Surjective (cols (law B D) u v)) :
    Det B u v ≠ 0 := by
  obtain ⟨p,hp⟩ := hs (M B 1 0)
  obtain ⟨q,hq⟩ := hs (M B 0 1)
  obtain ⟨h1,h2,h3,h4⟩ := C_tangent B he
  rw [← hp] at h1 h2
  rw [← hq] at h3 h4
  simp only [cols_apply,small,rhs,map_add,map_sub,map_smul,smul_eq_mul,C10 B D he,C01 B D he,
    mul_zero,add_zero,sub_zero,zero_add] at h1 h2 h3 h4
  have hh : Det B u v*(p 10*q 11-q 10*p 11) = 1 := by
    calc
      _ = (p 10*C B 1 0 u+p 11*C B 1 0 v)*(q 10*C B 0 1 u+q 11*C B 0 1 v) -
          (q 10*C B 1 0 u+q 11*C B 1 0 v)*(p 10*C B 0 1 u+p 11*C B 0 1 v) := by
        unfold Det;ring
      _ = 1 := by rw [h1,h2,h3,h4];ring
  exact left_ne_zero_of_mul_eq_one hh

theorem small_zero (he : 3 ≤ e) (hd : Det B u v ≠ 0) {w : Vec 15}
    (hw : cols (law B D) u v w = 0) : small (law B D) u v w = 0 := by
  have h1 := congrArg (C B 1 0) hw
  have h2 := congrArg (C B 0 1) hw
  simp only [cols_apply,small,rhs,map_add,map_sub,map_smul,smul_eq_mul,C10 B D he,C01 B D he,
    mul_zero,add_zero,sub_zero,zero_add,map_zero] at h1 h2
  have h10 : w 10 = 0 := by
    apply mul_left_cancel₀ hd
    unfold Det
    linear_combination C B 0 1 v*h1-C B 1 0 v*h2
  have h11 : w 11 = 0 := by
    apply mul_left_cancel₀ hd
    unfold Det
    linear_combination C B 1 0 u*h2-C B 0 1 u*h1
  have h3 := congrArg (C B 2 0) hw
  have h4 := congrArg (C B 1 1) hw
  have h5 := congrArg (C B 0 2) hw
  simp only [cols_apply,small,rhs,h10,h11,zero_smul,map_add,map_sub,map_smul,smul_eq_mul,
    C20 B D he,C11 B D he,C02 B D he,C10 B D he,C01 B D he,
    mul_zero,zero_mul,add_zero,sub_zero,zero_add,map_zero] at h3 h4 h5
  have hd' := pow_ne_zero 2 hd
  have h12 : w 12 = 0 := by
    apply mul_left_cancel₀ hd'
    unfold Det
    linear_combination (C B 0 1 v)^2*h3-C B 1 0 v*C B 0 1 v*h4+(C B 1 0 v)^2*h5
  have h13 : w 13 = 0 := by
    apply mul_left_cancel₀ hd'
    unfold Det
    linear_combination -2*C B 0 1 u*C B 0 1 v*h3+
      (C B 1 0 u*C B 0 1 v+C B 1 0 v*C B 0 1 u)*h4-2*C B 1 0 u*C B 1 0 v*h5
  have h14 : w 14 = 0 := by
    apply mul_left_cancel₀ hd'
    unfold Det
    linear_combination (C B 0 1 u)^2*h3-C B 1 0 u*C B 0 1 u*h4+(C B 1 0 u)^2*h5
  simp [small,h10,h11,h12,h13,h14]

/-- Rescale y by the square of the leading coefficient. This clears every
denominator and sends a failed chart to the zero coefficient vector. -/
def rescale (w : Vec 15) : Coeff :=
  ⟨w 9*w 0,w 9^3*w 1,w 9^5*w 2,w 9^5*w 3,w 9^3*w 4,w 9*w 5,
    w 9^5*w 6,w 9^3*w 7,w 9*w 8⟩

theorem rescale_pack (E : Coeff) : rescale (pack E) = E := by
  change Coeff.mk (1*E.p) (1^3*E.q) (1^5*E.r) (1^5*E.a) (1^3*E.b)
    (1*E.k) (1^5*E.c) (1^3*E.d) (1*E.j) = E
  simp

theorem rescale_rel (he : 3 ≤ e) (hs : Function.Surjective (cols (law B D) u v))
    {w : Vec 15} (hw : cols (law B D) u v w = 0) :
    relation (law B D) u (w 9^2 • v) (rescale w) := by
  have hz := small_zero B he (det_nonzero B he hs) hw
  rw [cols_apply,hz,add_zero,sub_eq_zero] at hw
  have hr := congrArg (fun x : Vec m ↦ w 9^5 • x) hw
  simp only [rhs,unpack] at hr
  simp only [relation,rhs,rescale,map_smul,LinearMap.smul_apply]
  linear_combination (norm := module) -hr

theorem rescale_det (he : 3 ≤ e) (hs : Function.Surjective (cols (law B D) u v))
    {w : Vec 15} (hw : w 9 ≠ 0) : Det B u (w 9^2 • v) ≠ 0 := by
  have he' : Det B u (w 9^2 • v) = w 9^2*Det B u v := by
    simp only [Det,map_smul,smul_eq_mul]
    ring
  rw [he']
  exact mul_ne_zero (pow_ne_zero _ hw) (det_nonzero B he hs)

end FiniteHilbert.Eight
