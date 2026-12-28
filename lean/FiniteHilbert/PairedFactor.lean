import FiniteHilbert.SignedForms

/-!
# Opposite nonzero eigenvalues of the centered operator

The factors A-a and A+a are negative adjoints, so their product
is self-adjoint for every solution.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}

variable {a : ℂ}

def factor (A : Module.End ℂ V) (a : ℂ) : Module.End ℂ V := A - a • 1

def paired (A : Module.End ℂ V) (a : ℂ) : Module.End ℂ V :=
  (factor A (-a)).comp (factor A a)

theorem factor_apply (A : Module.End ℂ V) (a : ℂ) (x : V) :
    factor A a x = A x - a • x := rfl

theorem neg_apply (A : Module.End ℂ V) (a : ℂ) (x : V) :
    factor A (-a) x = A x + a • x := by
  rw [factor_apply,neg_smul,sub_neg_eq_add]

theorem paired_eq (A : Module.End ℂ V) (a : ℂ) (x : V) :
    factor A a (factor A (-a) x) = paired A a x := by
  rw [paired,LinearMap.comp_apply,neg_apply,neg_apply,factor_apply,factor_apply,
    map_add,map_sub,map_smul,smul_add,smul_sub]
  abel

theorem factor_move (C : solutions A s) (a : ℂ) (x y : V) :
    C.val (factor A a x) y = -C.val x (factor A (-a) y) := by
  rw [factor,shift_eq,factor,neg_smul,sub_neg_eq_add]

theorem factor_unmove (C : solutions A s) (a : ℂ) (x y : V) :
    C.val (factor A (-a) x) y = -C.val x (factor A a y) := by
  rw [factor_move,neg_neg]

theorem paired_move (C : solutions A s) (a : ℂ) (x y : V) :
    C.val (paired A a x) y = C.val x (paired A a y) := by
  rw [paired,LinearMap.comp_apply,LinearMap.comp_apply,factor_unmove,factor_move,neg_neg]

theorem kills (ha : a ≠ 0) (C : solutions A s)
    (h : ∀ x y, C.val (factor A (-a) x) y = 0) : C = 0 := by
  have hm (x y : V) : C.val (factor A a x) y = 0 := by
    rw [factor_move,opposite C (factor A (-a) y),h,mul_zero,neg_zero]
  apply Subtype.ext
  ext x y
  have h₁ := h x y
  have h₂ := hm x y
  rw [neg_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h₁
  rw [factor_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h₂
  change C.val x y = 0
  exact (mul_eq_zero.mp (show a * C.val x y = 0 by linear_combination (h₁-h₂)/2)).resolve_left ha

end FiniteHilbert.Terminal.Quadrics
