import FiniteHilbert.PencilShear

/-! Uniqueness of the essential singular pencil on three or four variables. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.SingularPencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B : V →ₗ[K] Dual K V}

def Normal {U : Type*} [AddCommGroup U] [Module K U]
    (A B : V →ₗ[K] Dual K V) (F : U → U → Pair K) : Prop :=
  ∃ (w : Pair K ≃ₗ[K] Pair K) (g : V ≃ₗ[K] U),
    ∀ u v, w (values A B u v) = F (g u) (g v)

theorem Normal.compare {U V' : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V'] [Module K V'] {A' B' : V' →ₗ[K] Dual K V'} {F : U → U → Pair K}
    (h : Normal A B F) (k : Normal A' B' F) :
    ∃ (w : Pair K ≃ₗ[K] Pair K) (g : V ≃ₗ[K] V'),
      ∀ u v, w (values A B u v) = values A' B' (g u) (g v) := by
  obtain ⟨w,g,hg⟩ := h
  obtain ⟨r,f,hf⟩ := k
  refine ⟨w.trans r.symm,g.trans f.symm,fun u v ↦ ?_⟩
  apply r.injective
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,hg,hf]
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

variable [FiniteDimensional K V] [Infinite K] [NeZero (2 : K)]

theorem AllSingular.normal_three (h : AllSingular A B) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) (hd : finrank K V = 3) (he : Essential A B) :
    Normal A B threeForm := by
  obtain ⟨x,y,hl⟩ := h.link hs hs' (by omega) he
  obtain ⟨e,hf⟩ := hl.frame hs hs'
  let g := LinearEquiv.ofBijective _ (hf.full_three hd)
  refine ⟨LinearEquiv.refl _ _,g.symm,fun u v ↦ ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective u
  obtain ⟨q,rfl⟩ := g.surjective v
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact hf.table_three p q

theorem AllSingular.normal_four (h : AllSingular A B) (hs : ∀ u v, A u v = A v u)
    (hs' : ∀ u v, B u v = B v u) (hd : finrank K V = 4) (he : Essential A B) :
    Normal A B (fourForm (standard K)) := by
  obtain ⟨x,y,hl⟩ := h.link hs hs' hd.le he
  obtain ⟨e,hf⟩ := hl.frame hs hs'
  obtain ⟨z,hn,hz⟩ := hf.extra hd
  let g := LinearEquiv.ofBijective _ (hf.full_four hd hn hz)
  obtain ⟨w,hw⟩ := straighten _ (hf.active_value hd he hn hz)
  refine ⟨w,g.symm.trans (move w),fun u v ↦ ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective u
  obtain ⟨q,rfl⟩ := g.surjective v
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rw [show values A B (g p) (g q) = _ from hf.table_four hz p q,move_table,hw]

end FiniteHilbert.SingularPencil
