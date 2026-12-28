import FiniteHilbert.StretchParameters

/-!
# Realizing all parameters

For y in the supplementary generator space, the chain component of D(y)
is −Q(D(x),y) times x^s plus an arbitrary multiple of x^(s+1).
Adding half the weight of the top power to the skew action enforces the
Leibniz rule on products of supplementary generators.
-/

noncomputable section
open HilbertModality HilbertModality.Chain Module
namespace FiniteHilbert.Stretch
open OrbitParam

variable {s m d : ℕ} (g : Frame s m d) (r : ℕ) (p : Parameters d m r)

def sideValue : Vec m →ₗ[ℂ] Vec d :=
  -(dotForm m r (off g p.1)).smulRight (axis g (s-1)) +
    p.2.1.smulRight (axis g s) +
    (side g).comp (p.2.2.val + (weight g p.1 / 2) • LinearMap.id)

theorem sideValue_apply (y : Vec m) :
    sideValue g r p y =
      -(dotForm m r (off g p.1) y • axis g (s-1)) + p.2.1 y • axis g s +
      side g (p.2.2.val y + (weight g p.1 / 2) • y) := rfl

def realize : Endom d :=
  let U := (Pi.basisFun ℂ (Fin (s+1))).constr ℂ
    (fun i ↦ ((i.val : ℂ)+1) • (shift g r ^ i.val) p.1)
  (U.coprod (sideValue g r p)).comp g.symm.toLinearMap

theorem realize_axis (hs : 1 ≤ s) (i : ℕ) :
    realize g r p (axis g i) = ((i : ℂ)+1) • (shift g r ^ i) p.1 := by
  by_cases hi : i ≤ s
  · simp only [realize,axis,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,LinearMap.coprod_apply,unitVec,dif_pos hi,
      Basis.constr_basis,map_zero,add_zero]
  rw [axis_zero g (by omega),map_zero]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ i by omega)
  rw [hj,pow_add,nil_shift g r hs,zero_mul,LinearMap.zero_apply,smul_zero]

theorem realize_x (hs : 1 ≤ s) : realize g r p (axis g 0) = p.1 := by
  simp [realize_axis g r p hs]

theorem realize_side (y : Vec m) : realize g r p (side g y) = sideValue g r p y := by
  simp [realize,side_apply]

theorem realize_off (y : Vec m) :
    off g (realize g r p (side g y)) = p.2.2.val y + (weight g p.1 / 2) • y := by
  rw [realize_side,sideValue_apply,map_add,off_side,map_add,map_neg,map_smul,map_smul,
    off_axis,off_axis,smul_zero,smul_zero,neg_zero,zero_add,zero_add]

theorem realize_last (hs : 1 ≤ s) (y : Vec m) :
    coeffAt g (Fin.last s) (realize g r p (side g y)) = p.2.1 y := by
  rw [realize_side,sideValue_apply,map_add,coeff_side,add_zero,map_add,map_neg,map_smul,
    map_smul,coeff_axis,coeff_axis,Fin.val_last,if_neg (show s ≠ s-1 by omega),
    if_pos rfl,smul_zero,neg_zero,zero_add,smul_eq_mul,mul_one]

theorem realize_derivation (hs : 1 ≤ s) : realize g r p ∈ lawDerivations (law g r) := by
  apply Equations.derivation hs
  constructor
  · intro i
    rw [realize_x g r p hs,realize_axis g r p hs]
  · intro y
    rw [realize_x g r p hs,realize_side,sideValue_apply,map_add,shift_side,add_zero,
      map_add,map_neg,map_smul,map_smul,shift_top,smul_zero,add_zero,shift_axis,
      show s-1+1 = s by omega]
  intro u v
  rw [realize_x g r p hs,realize_off,realize_off,map_add,LinearMap.add_apply,
    map_add,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
  linear_combination (SymSq.mem_skew r _).mp p.2.2.property u v

theorem parameters_surjective (hs : 1 ≤ s) : Function.Surjective (parameters g r hs) := by
  intro a
  refine ⟨⟨realize g r a,realize_derivation g r a hs⟩,Prod.ext (realize_x g r a hs)
    (Prod.ext (LinearMap.ext (realize_last g r a hs)) (Subtype.ext (LinearMap.ext fun y ↦ ?_)))⟩
  change linearPart g (realize g r a) y = a.2.2.val y
  rw [linearPart_apply,realize_x g r a hs,realize_off,add_sub_cancel_right]

def derivationEquiv (hs : 1 ≤ s) :
    lawDerivations (law g r) ≃ₗ[ℂ] Parameters d m r :=
  LinearEquiv.ofBijective (parameters g r hs)
    ⟨parameters_injective g r hs,parameters_surjective g r hs⟩

end FiniteHilbert.Stretch
