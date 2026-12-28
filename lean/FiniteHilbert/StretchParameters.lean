import FiniteHilbert.SkewDimension
import FiniteHilbert.StretchLeibniz

/-! Reading the free parameters of a derivation of a stretched algebra. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Stretch
open OrbitParam
open SymSq (skew mem_skew)

variable {s m d : ℕ} (g : Frame s m d) (r : ℕ)

abbrev Parameters (d m r : ℕ) := Vec d × (Vec m →ₗ[ℂ] ℂ) × skew m r

def linearPart (D : Endom d) : Endom m :=
  (off g).comp (D.comp (side g)) - (weight g (D (axis g 0)) / 2) • LinearMap.id

theorem linearPart_apply (D : Endom d) (y : Vec m) :
    linearPart g D y = off g (D (side g y)) - (weight g (D (axis g 0)) / 2) • y := rfl

theorem linearPart_skew (hs : 1 ≤ s) (D : lawDerivations (law g r)) :
    linearPart g D.val ∈ skew m r := by
  apply (mem_skew r _).mpr
  intro u v
  rw [linearPart_apply,linearPart_apply,map_sub,LinearMap.sub_apply,map_sub,
    map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
  linear_combination (equations_of g r hs D.property).form u v

def parameters (hs : 1 ≤ s) : lawDerivations (law g r) →ₗ[ℂ] Parameters d m r where
  toFun D := (D.val (axis g 0),(coeffAt g (Fin.last s)).comp (D.val.comp (side g)),
    ⟨linearPart g D.val,linearPart_skew g r hs D⟩)
  map_add' D E := by
    refine Prod.ext rfl (Prod.ext (LinearMap.ext fun y ↦ ?_)
      (Subtype.ext (LinearMap.ext fun y ↦ ?_)))
    · change coeffAt g _ (D.val _ + E.val _) = _
      rw [map_add]
      rfl
    change linearPart g (D.val+E.val) y = linearPart g D.val y + linearPart g E.val y
    simp only [linearPart_apply,LinearMap.add_apply,map_add,add_div,add_smul]
    abel
  map_smul' c D := by
    refine Prod.ext rfl (Prod.ext (LinearMap.ext fun y ↦ ?_)
      (Subtype.ext (LinearMap.ext fun y ↦ ?_)))
    · change coeffAt g _ (c • D.val _) = _
      rw [map_smul]
      rfl
    change linearPart g (c • D.val) y = c • linearPart g D.val y
    simp only [linearPart_apply,LinearMap.smul_apply,map_smul,smul_sub,smul_eq_mul,
      mul_div_assoc,smul_smul]

theorem parameters_injective (hs : 1 ≤ s) : Function.Injective (parameters g r hs) := by
  intro D E he
  have hD := equations_of g r hs D.property
  have hE := equations_of g r hs E.property
  have hx : D.val (axis g 0) = E.val (axis g 0) := congrArg Prod.fst he
  apply Subtype.ext
  apply map_ext g
  · intro i
    rw [hD.powers,hE.powers,hx]
  intro y
  apply unique_vector g r
  · rw [hD.mixed,hE.mixed,hx]
  · have hl : linearPart g D.val y = linearPart g E.val y :=
      congrArg (fun p : Parameters d m r ↦ p.2.2.val y) he
    rw [linearPart_apply,linearPart_apply,hx] at hl
    exact sub_left_inj.mp hl
  exact congrArg (fun p : Parameters d m r ↦ p.2.1 y) he

end FiniteHilbert.Stretch
