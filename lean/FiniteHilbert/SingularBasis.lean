import FiniteHilbert.SingularBlock

/-! Completions of the three-dimensional block in dimensions three and four. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

def assemble (K : Type*) [Field K] [Module K V] (x y e z : V) : Four K →ₗ[K] V :=
  (block K x y e).coprod ((LinearMap.id : K →ₗ[K] K).smulRight z)

theorem assemble_apply (u : Four K) :
    assemble K x y e z u = block K x y e u.1 + u.2 • z := rfl

variable (h : Frame A B x y e)
include h

theorem Frame.full_three [FiniteDimensional K V] (hd : finrank K V = 3) :
    Function.Bijective (block K x y e) := by
  have hi := Function.LeftInverse.injective (show Function.LeftInverse
    (coord A B x e) (block K x y e) from h.section_eq)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim_three.trans hd.symm)).mp hi⟩

theorem Frame.extra [FiniteDimensional K V] (hd : finrank K V = 4) :
    ∃ z, z ≠ 0 ∧ coord A B x e z = 0 := by
  have hf := h.kernel_dimension
  haveI : Nontrivial (ker (coord A B x e)) :=
    (finrank_pos_iff (R := K)).mp (by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : ker (coord A B x e))
  exact ⟨z,fun hh ↦ hz (Subtype.ext hh),mem_ker.mp z.property⟩

theorem Frame.full_four [FiniteDimensional K V] (hd : finrank K V = 4)
    (hz : z ≠ 0) (hk : coord A B x e z = 0) :
    Function.Bijective (assemble K x y e z) := by
  have hi : Function.Injective (assemble K x y e z) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [assemble_apply] at hu
    have he := congrArg (coord A B x e) hu
    rw [map_add,h.section_eq,map_smul,hk,smul_zero,add_zero,map_zero] at he
    rw [he,map_zero,zero_add] at hu
    exact Prod.ext he ((smul_eq_zero.mp hu).resolve_right hz)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim_four.trans hd.symm)).mp hi⟩

end FiniteHilbert.SingularPencil
