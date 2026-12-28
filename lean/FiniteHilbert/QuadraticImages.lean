import FiniteHilbert.PairedFactor
import FiniteHilbert.TransferForms

/-!
# Restricting to an invariant subspace and taking shifted images
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}

def Stable (A : Module.End ℂ V) (U : Submodule ℂ V) : Prop := ∀ x ∈ U, A x ∈ U

def part (h : Stable A U) : Module.End ℂ U := A.restrict h

def send (U : Submodule ℂ V) (P : Module.End ℂ V) : U →ₗ[ℂ] ↥(U.map P) :=
  (P.comp U.subtype).codRestrict _ (fun x ↦ ⟨x.val,x.property,rfl⟩)

theorem sends (U : Submodule ℂ V) (P : Module.End ℂ V) :
    Function.Surjective (send U P) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

namespace Stable

variable (h : Stable A U)
include h

theorem shift (a : ℂ) : U.map (factor A a) ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact U.sub_mem (h _ hx) (U.smul_mem a hx)

theorem image : Stable A (U.map A) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h _ hx,rfl⟩

theorem shifted (a : ℂ) : Stable A (U.map (factor A a)) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨A x,h _ hx,by rw [factor_apply,factor_apply,map_sub,map_smul]⟩

theorem unshifted : U.map A ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem self : Step (part h) (part h.image) (send U A) (part h) true := by
  refine ⟨sends _ _,fun _ _ he ↦ by
    have he' := congrArg Subtype.val he
    exact Subtype.ext he',
    fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  intro s C x y
  rw [balanced,sign,if_pos rfl,neg_one_mul]

theorem double (a : ℂ) :
    Step (part h) (part ((h.shifted a).shifted (-a)))
      ((send (U.map (factor A a)) (factor A (-a))).comp (send U (factor A a)))
      (paired (part h) a) false := by
  refine ⟨(sends _ _).comp (sends _ _),fun _ _ he ↦ by
    have he' := congrArg Subtype.val he
    exact Subtype.ext he',
    ?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change factor A (-a) (factor A a (A x.val)) =
      A (factor A (-a) (factor A a x.val))
    simp only [factor_apply,map_sub,map_smul]
  · intro x
    simp only [paired,LinearMap.comp_apply,factor_apply,map_sub,map_smul]
  intro s C x y
  rw [paired_move,sign,if_neg (by decide),one_mul]

end Stable

end FiniteHilbert.Terminal.Quadrics
