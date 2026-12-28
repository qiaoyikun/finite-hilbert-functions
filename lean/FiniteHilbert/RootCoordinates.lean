import FiniteHilbert.RootCross

/-!
# Projective coordinates over the coefficient field

Here none denotes infinity. All pairs in a frame are distinct.
-/

namespace FiniteHilbert.BinaryForms

variable {K : Type*} [Field K]

section
variable [DecidableEq K]

def coordinate (a b c t : K) : Option K :=
  if t = b then none else some (num b a c t / num a b c t)

theorem coordinate_eq {a b c t x y z s : K} (h : Triple a b c) (h' : Triple x y z) :
    coordinate a b c t = coordinate x y z s ↔ Cross a b c t x y z s := by
  have ha := sub_ne_zero.mpr h.1.symm
  have hb := sub_ne_zero.mpr h.2.1.symm
  have hc := sub_ne_zero.mpr h.2.2.symm
  have hx := sub_ne_zero.mpr h'.1.symm
  have hy := sub_ne_zero.mpr h'.2.1.symm
  have hz := sub_ne_zero.mpr h'.2.2.symm
  unfold coordinate Cross
  split_ifs with ht hs hs
  · simp [num,ht,hs]
  · simp [num,ht,ha,hc,hy,sub_ne_zero.mpr hs]
  · simp [num,hs,hx,hz,hb,sub_ne_zero.mpr ht]
  have h₁ : num a b c t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht) hb
  have h₂ : num x y z s ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs) hy
  rw [Option.some.injEq,div_eq_div_iff h₁ h₂,mul_comm (num y x z s),eq_comm]

end

theorem cross_map (ι : K →+* ℂ) (a b c t x y z s : K) :
    Cross (ι a) (ι b) (ι c) (ι t) (ι x) (ι y) (ι z) (ι s) ↔
      Cross a b c t x y z s := by
  unfold Cross num
  rw [← ι.injective.eq_iff]
  simp only [map_sub,map_mul]

theorem triple_map (ι : K →+* ℂ) (a b c : K) :
    Triple (ι a) (ι b) (ι c) ↔ Triple a b c := by
  simp [Triple,Ne,ι.injective.eq_iff]

end FiniteHilbert.BinaryForms
