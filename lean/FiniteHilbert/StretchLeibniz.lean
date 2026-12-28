import FiniteHilbert.StretchShift

/-!
# The Leibniz equations in a stretched algebra

The image of x determines all its powers. The relations xy = 0
determine the product xD(y), and the products on the complementary
generators determine the symmetric part of their linear action.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Stretch
open OrbitParam

variable {s m d : ℕ} (g : Frame s m d) (r : ℕ)

def weight : Vec d →ₗ[ℂ] ℂ := ((s : ℂ)+1) • coeffAt g 0

theorem weight_apply (v : Vec d) : weight g v = ((s : ℂ)+1) * coeffAt g 0 v := rfl

structure Equations (D : Endom d) : Prop where
  powers : ∀ i : ℕ, D (axis g i) = ((i : ℂ)+1) • (shift g r ^ i) (D (axis g 0))
  mixed : ∀ y, shift g r (D (side g y)) =
    -(dotForm m r (off g (D (axis g 0))) y • axis g s)
  form : ∀ u v, dotForm m r (off g (D (side g u))) v + dotForm m r u (off g (D (side g v))) =
    weight g (D (axis g 0)) * dotForm m r u v

theorem top_image (hs : 1 ≤ s) (v : Vec d) :
    ((s : ℂ)+1) • (shift g r ^ s) v = weight g v • axis g s := by
  rw [top_pow g r hs,smul_smul,weight_apply]

theorem equations_of (hs : 1 ≤ s) {D : Endom d} (h : D ∈ lawDerivations (law g r)) :
    Equations g r D := by
  have hd := (mem_lawDerivations _ _).mp h
  have hp (i : ℕ) : D (axis g i) = ((i : ℂ)+1) • (shift g r ^ i) (D (axis g 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ea : axis g (i+1) = law g r (axis g 0) (axis g i) := by rw [axis_mul,zero_add]
      rw [ea,hd,comm g r (D _),
        axis_apply g r i,ih]
      change _ + shift g r (((i : ℂ)+1) • _) = _
      rw [map_smul,← End.mul_apply (shift g r) (shift g r ^ i),← pow_succ',Nat.cast_succ,
        add_smul ((i : ℂ)+1) 1,one_smul,add_comm]
  refine ⟨hp,?_,?_⟩
  · intro y
    have he := hd (axis g 0) (side g y)
    rw [axis_side,map_zero,mul_side] at he
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he.symm)
  intro u v
  have he := hd (side g u) (side g v)
  rw [side_mul,map_smul,hp,top_image g r hs,smul_smul,mul_comm,
    mul_side,comm g r (side g u),mul_side,dotForm_symm r (off g (D (side g v))),← add_smul] at he
  exact smul_left_injective ℂ (axis_ne g) he.symm

variable {g r} {D : Endom d}

theorem Equations.axis_axis (h : Equations g r D) (i j : ℕ) :
    D (law g r (axis g i) (axis g j)) =
      law g r (D (axis g i)) (axis g j) + law g r (axis g i) (D (axis g j)) := by
  rw [axis_mul,h.powers,h.powers i,h.powers j,comm g r _ (axis g j),axis_apply,axis_apply,
    map_smul,map_smul,← End.mul_apply (shift g r ^ (j+1)) (shift g r ^ i),
    ← End.mul_apply (shift g r ^ (i+1)) (shift g r ^ j),← pow_add,← pow_add,
    show j+1+i = i+j+1 by omega,show i+1+j = i+j+1 by omega,← add_smul]
  congr 1
  push_cast
  ring

theorem Equations.axis_side (h : Equations g r D) (i : ℕ) (y : Vec m) :
    D (law g r (axis g i) (side g y)) =
      law g r (D (axis g i)) (side g y) + law g r (axis g i) (D (side g y)) := by
  rw [Stretch.axis_side,map_zero,mul_side,axis_apply,pow_succ,End.mul_apply,h.mixed]
  cases i with
  | zero => rw [pow_zero,End.one_apply,add_neg_cancel]
  | succ i =>
    rw [h.powers,pow_succ' (shift g r) i,End.mul_apply,map_smul,off_shift,
      smul_zero,map_zero,LinearMap.zero_apply,zero_smul,zero_add,
      map_neg,map_smul,← pow_succ',pow_axis,axis_zero g (show s < i.succ+s by omega),smul_zero,neg_zero]

theorem Equations.side_side (hs : 1 ≤ s) (h : Equations g r D) (u v : Vec m) :
    D (law g r (side g u) (side g v)) =
      law g r (D (side g u)) (side g v) + law g r (side g u) (D (side g v)) := by
  rw [side_mul,map_smul,h.powers,top_image g r hs,smul_smul,mul_comm,
    mul_side,comm g r (side g u),mul_side,dotForm_symm r (off g (D (side g v))),← add_smul,h.form]

theorem Equations.derivation (hs : 1 ≤ s) (h : Equations g r D) :
    D ∈ lawDerivations (law g r) := by
  apply LinearMap.mem_ker.mpr
  have zero {u v} (he : D (law g r u v) =
      law g r (D u) v + law g r u (D v)) : leibniz (law g r) D u v = 0 := by
    rw [leibniz_apply,sub_sub,he,sub_self]
  apply map_ext g <;> intro <;> apply map_ext g <;> intro
  · exact zero (h.axis_axis _ _)
  · exact zero (h.axis_side _ _)
  · apply zero
    rw [comm g r (side g _),comm g r (D _) (axis g _),comm g r (side g _),
      add_comm (law g r _ _)]
    exact h.axis_side _ _
  exact zero (h.side_side hs _ _)

end FiniteHilbert.Stretch
