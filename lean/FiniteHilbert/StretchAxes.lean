import FiniteHilbert.StretchedOrder
import FiniteHilbert.DerivationDimension

/-! Coordinates for the powers of x and the complementary generators. -/

noncomputable section
open HilbertModality HilbertModality.Chain Module
namespace FiniteHilbert.Stretch

variable {s m d : ℕ} (g : Frame s m d) (r : ℕ)

def axis (i : ℕ) : Vec d := g (unitVec s i,0)

def side : Vec m →ₗ[ℂ] Vec d := g.toLinearMap.comp (LinearMap.inr ℂ _ _)

def off : Vec d →ₗ[ℂ] Vec m := (LinearMap.snd ℂ _ _).comp g.symm.toLinearMap

def coeffAt (i : Fin (s+1)) : Vec d →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp ((LinearMap.fst ℂ _ _).comp g.symm.toLinearMap)

theorem axis_fin (i : Fin (s+1)) :
    axis g i.val = g (Pi.basisFun ℂ (Fin (s+1)) i,0) := by
  rw [axis,unitVec,dif_pos (show i.val ≤ s by omega)]

theorem axis_zero {i : ℕ} (h : s < i) : axis g i = 0 := by
  simp [axis,unitVec,not_le.mpr h]

theorem axis_ne : axis g s ≠ 0 := by
  simp [axis,unit_ne_zero]

theorem side_apply (y : Vec m) : side g y = g (0,y) := rfl

@[simp] theorem off_axis (i : ℕ) : off g (axis g i) = 0 := by simp [off,axis]
@[simp] theorem off_side (y : Vec m) : off g (side g y) = y := by simp [off,side]

@[simp] theorem coeff_side (i : Fin (s+1)) (y : Vec m) :
    coeffAt g i (side g y) = 0 := by simp [coeffAt,side]

theorem coeff_axis (i : Fin (s+1)) (j : ℕ) :
    coeffAt g i (axis g j) = if i.val = j then 1 else 0 := by
  simp only [coeffAt,axis,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearMap.fst_apply,LinearMap.proj_apply,unitVec]
  split
  · simp [Pi.single_apply,Fin.ext_iff]
  simp [show i.val ≠ j by omega]

theorem map_ext {W : Type} [AddCommGroup W] [Module ℂ W] {f h : Vec d →ₗ[ℂ] W}
    (hx : ∀ i : Fin (s+1), f (axis g i.val) = h (axis g i.val))
    (hy : ∀ y, f (side g y) = h (side g y)) : f = h := by
  let inc := g.toLinearMap.comp (LinearMap.inl ℂ (Vec (s+1)) (Vec m))
  have he : f.comp inc = h.comp inc := by
    refine (Pi.basisFun ℂ (Fin (s+1))).ext fun i ↦ ?_
    simpa only [axis_fin] using hx i
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨⟨x,y⟩,rfl⟩ := g.surjective v
  have decomp : g (x,y) = inc x + side g y := by
    change g (x,y) = g (x,0) + g (0,y)
    simp [← map_add]
  rw [decomp,map_add,map_add,hy,show f (inc x) = h (inc x) from DFunLike.congr_fun he x]

theorem unit_mul (s i j : ℕ) :
    table s (unitVec s i) (unitVec s j) = unitVec s (i+j+1) := by
  by_cases hi : i ≤ s
  · by_cases hj : j ≤ s
    · rw [unitVec,dif_pos hi,unitVec,dif_pos hj]
      simp only [table,Basis.constr_basis]
    simp [unitVec,hj,show ¬ i+j+1 ≤ s by omega]
  simp [unitVec,hi,show ¬ i+j+1 ≤ s by omega]

theorem axis_mul (i j : ℕ) :
    law g r (axis g i) (axis g j) = axis g (i+j+1) := by
  simp [axis,law_apply,unit_mul]

theorem axis_side (i : ℕ) (y : Vec m) : law g r (axis g i) (side g y) = 0 := by
  simp [axis,side_apply,law_apply]

theorem mul_side (v : Vec d) (y : Vec m) :
    law g r v (side g y) = dotForm m r (off g v) y • axis g s := by
  obtain ⟨⟨x,u⟩,rfl⟩ := g.surjective v
  simp [axis,side_apply,law_apply,off,← map_smul]

theorem side_mul (u v : Vec m) :
    law g r (side g u) (side g v) = dotForm m r u v • axis g s := by
  rw [mul_side,off_side]

end FiniteHilbert.Stretch
