import FiniteHilbert.RootCoordinates

/-!
# Descent of a projective match to the coefficient field

The cancellation of the denominators works over any field.
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] {u v : Fin d → K}

def Mobius (u v : Fin d → K) : Prop :=
  ∃ A B C D : K, D*A ≠ B*C ∧ ∀ i, B + u i*A = v i * (D + u i*C)

theorem denominator_ne {A B C D t s : K} (hn : D*A ≠ B*C)
    (h : B + t*A = s * (D + t*C)) : D + t*C ≠ 0 := by
  intro he
  rw [he,mul_zero] at h
  apply hn
  linear_combination A*he - C*h

theorem Mobius.affine (a b : K) (hb : b ≠ 0) (he : ∀ i, v i = a + b * u i) :
    Mobius u v :=
  ⟨b,a,0,1,by simp [hb],fun i ↦ by simp [he,mul_comm]⟩

theorem mobius_cross {a b c x y z : K} (h : Triple a b c) (h' : Triple x y z)
    (he : ∀ r, Cross a b c (u r) x y z (v r)) : Mobius u v := by
  let U := (c-a)*(z-y)
  let V := (c-b)*(z-x)
  have hU : U ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h.2.1.symm) (sub_ne_zero.mpr h'.2.2.symm)
  have hV : V ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h.2.2.symm) (sub_ne_zero.mpr h'.2.1.symm)
  refine ⟨x*U-y*V,y*a*V-x*b*U,U-V,a*V-b*U,?_,fun r ↦ ?_⟩
  · apply sub_ne_zero.mp
    convert mul_ne_zero (mul_ne_zero hU hV)
      (mul_ne_zero (sub_ne_zero.mpr h'.1) (sub_ne_zero.mpr h.1)) using 1
    ring
  have e := he r
  unfold Cross num at e
  unfold U V
  linear_combination -e

theorem Mobius.lift (ι : K →+* ℂ) (h : Mobius u v) :
    ι ∘ v ∈ images (ι ∘ u) := by
  obtain ⟨A,B,C,D,hn,he⟩ := h
  refine ⟨frame ![ι D,ι B] ![ι C,ι A] (by simp [← map_mul,ι.injective.ne hn]),fun i ↦ ?_⟩
  change OnLine (frame _ _ _ (tip _)) _
  simpa [OnLine,frame_apply] using congrArg ι (he i)

end FiniteHilbert.BinaryForms
