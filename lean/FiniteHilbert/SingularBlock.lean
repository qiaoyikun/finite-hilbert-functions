import FiniteHilbert.SingularFrame
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! Coordinate forms and a simultaneous right inverse. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

abbrev Pair (K : Type*) := Fin 2 → K
abbrev Three (K : Type*) := K × Pair K
abbrev Four (K : Type*) := Three K × K

def coord (A B : V →ₗ[K] Dual K V) (x e : V) : V →ₗ[K] Three K :=
  (B x).prod (LinearMap.pi fun i ↦ ![A e,B e] i)

def block (K : Type*) [Field K] [Module K V] (x y e : V) : Three K →ₗ[K] V :=
  ((LinearMap.id : K →ₗ[K] K).smulRight e).coprod
    (((LinearMap.proj (φ := fun _ : Fin 2 ↦ K) (R := K) 0).smulRight y) +
     ((LinearMap.proj (φ := fun _ : Fin 2 ↦ K) (R := K) 1).smulRight x))

theorem block_apply (u : Three K) :
    block K x y e u = u.1 • e + (u.2 0 • y + u.2 1 • x) := rfl

theorem coord_eq (v : V) : coord A B x e v = (B x v,![A e v,B e v]) := by
  ext i
  · rfl
  fin_cases i <;> rfl

theorem dim_three : finrank K (Three K) = 3 := by simp [Three,Pair,finrank_prod]

theorem dim_four : finrank K (Four K) = 4 := by simp [Four,finrank_prod,dim_three]

variable (h : Frame A B x y e)
include h

theorem Frame.cross :
    A e x = 0 ∧ A e y = 1 ∧ B e x = 1 ∧ B e y = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.symA,h.left,zero_apply]
  · rw [h.symA,h.shared,h.unit]
  · rw [h.symB,h.unit]
  rw [h.symB,h.right,zero_apply]

theorem Frame.section_eq (u : Three K) :
    coord A B x e (block K x y e u) = u := by
  obtain ⟨hx,hy⟩ := h.vanish h.symA h.symB
  obtain ⟨ax,ay,bx,by'⟩ := h.cross
  rw [coord_eq,block_apply]
  apply Prod.ext
  · simp [h.unit,hx,hy]
  funext i
  fin_cases i <;> simp [ax,ay,bx,by',h.nullA,h.nullB]

theorem Frame.onto : Function.Surjective (coord A B x e) :=
  fun u ↦ ⟨_,h.section_eq u⟩

theorem Frame.kernel_dimension [FiniteDimensional K V] :
    3 + finrank K (ker (coord A B x e)) = finrank K V := by
  have hd := (coord A B x e).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h.onto,finrank_top,dim_three] at hd
  exact hd

end FiniteHilbert.SingularPencil
