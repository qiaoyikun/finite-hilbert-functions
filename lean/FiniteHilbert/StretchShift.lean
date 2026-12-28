import FiniteHilbert.StretchAxes

/-! Multiplication by x shifts the power basis. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Stretch

variable {s m d : ℕ} (g : Frame s m d) (r : ℕ)

def shift : End ℂ (Vec d) := law g r (axis g 0)

theorem shift_axis (i : ℕ) : shift g r (axis g i) = axis g (i+1) := by
  rw [shift,axis_mul,zero_add]

theorem shift_side (y : Vec m) : shift g r (side g y) = 0 := axis_side g r _ _

theorem pow_axis (i j : ℕ) : (shift g r ^ i) (axis g j) = axis g (i+j) := by
  induction i with
  | zero => rw [pow_zero,End.one_apply,zero_add]
  | succ i ih => rw [pow_succ',End.mul_apply,ih,shift_axis,Nat.succ_add]

theorem pow_side (i : ℕ) (y : Vec m) : (shift g r ^ (i+1)) (side g y) = 0 := by
  rw [pow_succ,End.mul_apply,shift_side,map_zero]

theorem axis_apply (i : ℕ) (v : Vec d) :
    law g r (axis g i) v = (shift g r ^ (i+1)) v := by
  have he : law g r (axis g i) = (shift g r ^ (i+1)) := by
    apply map_ext g
    · intro j
      rw [axis_mul,pow_axis,show i+1+j.val = i+j.val+1 by omega]
    intro y
    rw [axis_side,pow_side]
  rw [he]

theorem top_pow (hs : 1 ≤ s) (v : Vec d) :
    (shift g r ^ s) v = coeffAt g 0 v • axis g s := by
  have he : shift g r ^ s = (coeffAt g 0).smulRight (axis g s) := by
    apply map_ext g
    · intro i
      rw [pow_axis,LinearMap.smulRight_apply,coeff_axis,Fin.val_zero]
      by_cases hi : 0 = i.val
      · rw [if_pos hi,← hi,add_zero,one_smul]
      rw [if_neg hi,axis_zero g (show s < s+i.val by omega),zero_smul]
    intro y
    rw [LinearMap.smulRight_apply,coeff_side,zero_smul]
    have h := pow_side g r (s-1) y
    rwa [show s-1+1 = s by omega] at h
  rw [he,LinearMap.smulRight_apply]

theorem shift_top : shift g r (axis g s) = 0 := by rw [shift_axis,axis_zero g (by omega)]

theorem nil_shift (hs : 1 ≤ s) : shift g r ^ (s+1) = 0 := by
  apply LinearMap.ext
  intro v
  rw [pow_succ',End.mul_apply,top_pow g r hs,map_smul,shift_top,smul_zero]
  rfl

theorem off_shift (v : Vec d) : off g (shift g r v) = 0 := by
  have he : (off g).comp (shift g r) = 0 := by
    apply map_ext g <;> intro
    · rw [LinearMap.comp_apply,shift_axis,off_axis,LinearMap.zero_apply]
    rw [LinearMap.comp_apply,shift_side,map_zero,LinearMap.zero_apply]
  exact DFunLike.congr_fun he v

theorem coord_shift (i : Fin (s+1)) (hi : i.val < s) (v : Vec d) :
    coeffAt g ⟨i.val+1,by omega⟩ (shift g r v) = coeffAt g i v := by
  have he : (coeffAt g ⟨i.val+1,by omega⟩).comp (shift g r) = coeffAt g i := by
    apply map_ext g
    · intro j
      rw [LinearMap.comp_apply,shift_axis,coeff_axis,coeff_axis]
      simp
    intro y
    rw [LinearMap.comp_apply,shift_side,map_zero,coeff_side]
  exact DFunLike.congr_fun he v

theorem unique_vector {u v : Vec d} (hx : shift g r u = shift g r v)
    (hy : off g u = off g v) (hz : coeffAt g (Fin.last s) u = coeffAt g (Fin.last s) v) :
    u = v := by
  apply g.symm.injective
  refine Prod.ext (funext fun i ↦ ?_) hy
  change coeffAt g i u = coeffAt g i v
  by_cases hi : i.val < s
  · rw [← coord_shift g r i hi,hx,coord_shift g r i hi]
  rw [show i = Fin.last s by apply Fin.ext; simp; omega]
  exact hz

end FiniteHilbert.Stretch
