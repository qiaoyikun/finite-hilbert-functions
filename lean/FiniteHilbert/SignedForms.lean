import FiniteHilbert.CubicEquation

/-!
# Symmetric and alternating solutions of a centered equation

Write A = T - (t/2)I. The dual eigenspace at t on quadrics consists
of symmetric bilinear forms on which A is skew-adjoint. Passing to
the image of A exchanges symmetric and alternating forms.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}

abbrev Bilin (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] Dual ℂ V

def sign (s : Bool) : ℂ := if s then -1 else 1

def solutions (A : Module.End ℂ V) (s : Bool) : Submodule ℂ (Bilin V) where
  carrier := {C | (∀ x y, C y x = sign s * C x y) ∧
    ∀ x y, C (A x) y = -C x (A y)}
  zero_mem' := by simp
  add_mem' := by
    intro C E h g
    exact ⟨fun x y ↦ by
      simp only [LinearMap.add_apply,h.1 x y,g.1 x y,mul_add],
      fun x y ↦ by simp only [LinearMap.add_apply,h.2 x y,g.2 x y,neg_add]⟩
  smul_mem' := by
    intro c C h
    exact ⟨fun x y ↦ by
      simp only [LinearMap.smul_apply,smul_eq_mul,h.1 x y,mul_left_comm c],
      fun x y ↦ by simp only [LinearMap.smul_apply,smul_eq_mul,h.2 x y,mul_neg]⟩

abbrev size (A : Module.End ℂ V) (s : Bool) := finrank ℂ (solutions A s)

theorem opposite (C : solutions A s) (x y : V) :
    C.val y x = sign s * C.val x y := C.property.1 x y

theorem balanced (C : solutions A s) (x y : V) :
    C.val (A x) y = -C.val x (A y) := C.property.2 x y

theorem shift_eq (C : solutions A s) (a : ℂ) (x y : V) :
    C.val ((A-a • 1) x) y = -C.val x ((A+a • 1) y) := by
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_sub,map_add,map_smul,smul_eq_mul,balanced]
  ring

theorem vanishes (C : solutions A true) (x : V) : C.val x x = 0 := by
  have := opposite C x x
  rw [sign,if_pos rfl] at this
  linear_combination this / 2

end FiniteHilbert.Terminal.Quadrics
