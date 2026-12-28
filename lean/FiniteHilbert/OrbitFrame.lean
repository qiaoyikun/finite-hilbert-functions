import FiniteHilbert.OrbitVariation

/-!
# Endomorphisms in the tangent space of the parameter domain

At every point with nonzero multiplier the matrix part of a velocity
is arbitrary. Changing only the scalar coordinate changes the derivative
of the multiplier by an arbitrary scalar.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.OrbitParam

variable {d : ℕ} {x : Param d}

def matrixRate (d : ℕ) : Param d →ₗ[ℂ] Endom d where
  toFun := matrixMap
  map_add' a b := by
    have he : mat (a+b) = mat a + mat b := Matrix.ext fun _ _ ↦ rfl
    rw [matrixMap,he,map_add]
    rfl
  map_smul' c a := by
    have he : mat (c • a) = c • mat a := Matrix.ext fun _ _ ↦ rfl
    rw [matrixMap,he,map_smul]
    rfl

theorem determinant_ne (hx : scale x ≠ 0) : (mat x).det ≠ 0 :=
  fun h ↦ hx (by simp [scale,h])

theorem frame_bijective (hx : scale x ≠ 0) : Function.Bijective (matrixMap x) := by
  have hi : Function.Injective (matrixMap x) := by
    intro u v h
    apply smul_right_injective (Vec d) (determinant_ne hx)
    exact (adj_apply (mat x) u).symm.trans
      ((congrArg (Matrix.toLin' (mat x).adjugate) h).trans (adj_apply (mat x) v))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def frame (hx : scale x ≠ 0) : Vec d ≃ₗ[ℂ] Vec d :=
  LinearEquiv.ofBijective (matrixMap x) (frame_bijective hx)

def relative (hx : scale x ≠ 0) : Param d →ₗ[ℂ] Endom d :=
  (frame hx).symm.toLinearMap.compRight.comp (matrixRate d)

theorem frame_relative (hx : scale x ≠ 0) (h : Param d) (u : Vec d) :
    matrixMap x (relative hx h u) = matrixMap h u :=
  (frame hx).apply_symm_apply _

theorem relative_vertical (hx : scale x ≠ 0) (c : ℂ) :
    relative hx (vertical d c) = 0 := by
  apply LinearMap.ext
  intro v
  apply (frame_bijective hx).1
  rw [frame_relative,vertical_zero,LinearMap.zero_apply,map_zero]

theorem relative_surjective (hx : scale x ≠ 0) : Function.Surjective (relative hx) := by
  intro T
  let M := LinearMap.toMatrix' ((matrixMap x).comp T)
  let h : Param d := Sum.elim (fun p ↦ M p.1 p.2) (fun _ ↦ 0)
  have hm : matrixMap h = (matrixMap x).comp T := Matrix.toLin'_toMatrix' _
  refine ⟨h,LinearMap.ext fun u ↦ (frame_bijective hx).1 ?_⟩
  rw [frame_relative,hm,LinearMap.comp_apply]

def adjusted (hx : scale x ≠ 0) : Param d →ₗ[ℂ] Endom d :=
  scale x • relative hx - (scaleRate x).smulRight LinearMap.id

theorem adjusted_apply (hx : scale x ≠ 0) (h : Param d) :
    adjusted hx h = scale x • relative hx h - scaleRate x h • LinearMap.id := rfl

theorem adjusted_surjective (hx : scale x ≠ 0) : Function.Surjective (adjusted hx) := by
  intro T
  obtain ⟨h,hh⟩ := relative_surjective hx ((scale x)⁻¹ • T)
  let c := scaleRate x h / (mat x).det ^ 2
  have hc : scaleRate x (vertical d c) = scaleRate x h :=
    (scale_vertical x c).trans (div_mul_cancel₀ _ (pow_ne_zero 2 (determinant_ne hx)))
  exact ⟨h - vertical d c,by
    rw [adjusted_apply,map_sub,map_sub,relative_vertical,hc,sub_self,sub_zero,
      zero_smul,sub_zero,hh,smul_inv_smul₀ hx]⟩

end FiniteHilbert.OrbitParam
