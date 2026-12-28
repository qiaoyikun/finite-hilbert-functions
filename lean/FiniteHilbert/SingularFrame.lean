import FiniteHilbert.PencilLink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Splitting off the common three-dimensional block of a singular pencil. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V} {x y e z : V}

structure Frame (A B : V →ₗ[K] Dual K V) (x y e : V) : Prop extends Link A B x y where
  symA : ∀ u v, A u v = A v u
  symB : ∀ u v, B u v = B v u
  unit : B x e = 1
  nullA : A e e = 0
  nullB : B e e = 0

theorem Link.vanish (h : Link A B x y) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) : B x x = 0 ∧ B x y = 0 := by
  constructor
  · rw [← h.shared,hs,h.left,zero_apply]
  rw [hs',h.right,zero_apply]

theorem Link.frame [NeZero (2 : K)] (h : Link A B x y) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) : ∃ e, Frame A B x y e := by
  have he : ∃ u, B x u ≠ 0 := by
    by_contra! hn
    exact h.active (LinearMap.ext hn)
  obtain ⟨u,hu⟩ := he
  let v := (B x u)⁻¹ • u
  have hv : B x v = 1 := by simp [v,hu]
  have ax : A v x = 0 := by rw [hs,h.left,zero_apply]
  have ay : A v y = 1 := by rw [hs,h.shared,hv]
  have bx : B v x = 1 := (hs' v x).trans hv
  have by' : B v y = 0 := by rw [hs',h.right,zero_apply]
  obtain ⟨hx,hy⟩ := h.vanish hs hs'
  refine ⟨v - (B v v / 2) • x - (A v v / 2) • y,h,hs,hs',?_,?_,?_⟩
  · simp [hv,hx,hy]
  · simp [h.left,h.shared,hx,hy,hv,ax,ay]
    field_simp
    ring
  · simp [h.right,hx,hy,hv,bx,by']
    field_simp
    ring

end FiniteHilbert.SingularPencil
