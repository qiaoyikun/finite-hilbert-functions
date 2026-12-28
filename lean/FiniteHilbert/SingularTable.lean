import FiniteHilbert.SingularBasis
import FiniteHilbert.SingularTest

/-! Reading the two forms on the block and its simultaneous orthogonal complement. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

def values (A B : V →ₗ[K] Dual K V) (u v : V) : Pair K := ![A u v,B u v]

def threeForm (u v : Three K) : Pair K := u.1 • v.2 + v.1 • u.2

def fourForm (d : Pair K) (u v : Four K) : Pair K :=
  threeForm u.1 v.1 + (u.2 * v.2) • d

theorem values_zero {u v : V} :
    values A B u v = 0 ↔ A u v = 0 ∧ B u v = 0 := by
  constructor
  · exact fun h ↦ ⟨congrFun h 0,congrFun h 1⟩
  rintro ⟨ha,hb⟩
  funext i
  fin_cases i <;> simp [values,ha,hb]

theorem values_sum (u v w : V) (a : K) :
    values A B (u + a • v) w = values A B u w + a • values A B v w := by
  funext i
  fin_cases i <;> simp [values]

variable (h : Frame A B x y e)
include h

theorem Frame.symm (u v : V) : values A B u v = values A B v u := by
  unfold values
  rw [h.symA u v,h.symB u v]

theorem Frame.read (p : Three K) (v : V) :
    values A B (block K x y e p) v = threeForm p (coord A B x e v) := by
  rw [coord_eq,block_apply]
  funext i
  fin_cases i <;> simp [values,threeForm,h.left,h.right,h.shared,mul_comm]

theorem Frame.table_three (p q : Three K) :
    values A B (block K x y e p) (block K x y e q) = threeForm p q := by
  rw [h.read,h.section_eq]

theorem Frame.transverse (hz : coord A B x e z = 0) (p : Four K) :
    values A B z (assemble K x y e z p) = p.2 • values A B z z := by
  rw [h.symm,assemble_apply,values_sum,h.read,hz]
  simp [threeForm]

theorem Frame.table_four (hz : coord A B x e z = 0) (p q : Four K) :
    values A B (assemble K x y e z p) (assemble K x y e z q) =
    fourForm (values A B z z) p q := by
  have he : coord A B x e (assemble K x y e z q) = q.1 := by
    rw [assemble_apply,map_add,h.section_eq,map_smul,hz,smul_zero,add_zero]
  rw [assemble_apply p,values_sum,h.read,he,h.transverse hz,smul_smul,fourForm]

theorem Frame.active_value [FiniteDimensional K V] (hd : finrank K V = 4)
    (he : Essential A B) (hn : z ≠ 0) (hz : coord A B x e z = 0) :
    values A B z z ≠ 0 := by
  intro hv
  have hzero (u : V) : A z u = 0 ∧ B z u = 0 := by
    obtain ⟨p,rfl⟩ := (h.full_four hd hn hz).2 u
    exact values_zero.mp ((h.transverse hz p).trans (by rw [hv,smul_zero]))
  exact hn (he z (LinearMap.ext fun u ↦ (hzero u).1) (LinearMap.ext fun u ↦ (hzero u).2))

end FiniteHilbert.SingularPencil
