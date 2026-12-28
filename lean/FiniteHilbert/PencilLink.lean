import FiniteHilbert.FiveCovectors

/-! A degree-one vector in the radical of an entire pencil. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {t : Fin 5 → K} {z : Fin 5 → V}

structure Link (A B : V →ₗ[K] Dual K V) (x y : V) : Prop where
  left : A x = 0
  right : B y = 0
  shared : A y = B x
  active : B x ≠ 0

theorem Five.link [FiniteDimensional K V] (h : Five A B t z) (hd : finrank K V ≤ 4) :
    ∃ x y, Link A B x y := by
  obtain ⟨i,j,hij,c,hc⟩ := h.proportional hd
  let y := (t i - t j)⁻¹ • (z i - c • z j)
  have he : A y = B (z i) := by
    have ha : A (z i - c • z j) = (t i - t j) • B (z i) := by
      rw [map_sub,map_smul,h.member,h.member,smul_comm c (t j),hc]
      exact (sub_smul (t i) (t j) (B (z i))).symm
    unfold y
    rw [map_smul,ha]
    exact inv_smul_smul₀ (sub_ne_zero.mpr (h.distinct.ne hij)) _
  have hb : B y = 0 := by simp [y,hc]
  have hx : B (z i - t i • y) = B (z i) := by rw [map_sub,map_smul,hb,smul_zero,sub_zero]
  refine ⟨z i - t i • y,y,?_,hb,he.trans hx.symm,by rw [hx]; exact h.active i⟩
  rw [map_sub,map_smul,he,h.member,sub_self]

theorem Link.singular {x y : V} (h : Link A B x y) {r s : K} (h₀ : r ≠ 0 ∨ s ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ (r • A + s • B) v = 0 := by
  refine ⟨r • x - s • y,?_,?_⟩
  · intro he
    rcases h₀ with hr|hs
    · have hu := congrArg B he
      rw [map_sub,map_smul,map_smul,h.right,smul_zero,sub_zero,map_zero] at hu
      exact h.active ((smul_eq_zero.mp hu).resolve_left hr)
    have hu := congrArg A he
    rw [map_sub,map_smul,map_smul,h.left,h.shared,smul_zero,map_zero,zero_sub,neg_eq_zero] at hu
    exact h.active ((smul_eq_zero.mp hu).resolve_left hs)
  · simp only [add_apply,smul_apply,map_sub,map_smul,h.left,h.right,h.shared,smul_zero,
      zero_add,add_zero,sub_eq_zero]
    exact smul_comm r s (B x)

end FiniteHilbert.SingularPencil
