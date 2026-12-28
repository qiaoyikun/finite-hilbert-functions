import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-!
# Extending endomorphisms of the last layer by the identity

Fix one linear retraction for a subspace. Its kernel supplies the
complement on which all extended maps act as the identity.
-/

noncomputable section
open Module
namespace FiniteHilbert.Terminal

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E] {S : Submodule k E}

def retract (S : Submodule k E) : E →ₗ[k] S :=
  (LinearMap.exists_extend (LinearMap.id (M := S) (R := k))).choose

@[simp] theorem retract_val (x : S) : retract S x.val = x :=
  DFunLike.congr_fun (LinearMap.exists_extend (LinearMap.id (M := S) (R := k))).choose_spec x

def prolong (f : S →ₗ[k] S) : E →ₗ[k] E :=
  LinearMap.id + S.subtype.comp ((f - LinearMap.id).comp (retract S))

theorem prolong_apply (f : S →ₗ[k] S) (x) :
    prolong f x = x + (f (retract S x) - retract S x).val := rfl

theorem prolong_val (f : S →ₗ[k] S) (x : S) :
    prolong f x.val = (f x).val := by
  rw [prolong_apply,retract_val,Submodule.coe_sub]
  abel

theorem prolong_mul (f g : S →ₗ[k] S) (x) :
    prolong f (prolong g x) = prolong (f.comp g) x := by
  rw [prolong_apply g,map_add,prolong_val,map_sub,prolong_apply,prolong_apply,
    LinearMap.comp_apply,Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_sub]
  abel

theorem prolong_zero (f : S →ₗ[k] S) (x) :
    prolong f x = 0 ↔ ∃ z : S, z.val = x ∧ f z = 0 := by
  constructor
  · intro hx
    have he : f (retract S x) = 0 := by
      have h := congrArg (retract S) hx
      rw [prolong_apply,map_add,retract_val,map_zero] at h
      rwa [add_comm,sub_add_cancel] at h
    rw [prolong_apply,he,zero_sub,Submodule.coe_neg,← sub_eq_add_neg,sub_eq_zero] at hx
    exact ⟨_,hx.symm,he⟩
  rintro ⟨z,rfl,hz⟩
  rw [prolong_val,hz]
  rfl

end FiniteHilbert.Terminal
