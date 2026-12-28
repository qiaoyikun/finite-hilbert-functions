import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Push

/-! Extending a partial lifting and improving its image by a rank-one map. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.LinearLift

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : U →ₗ[K] W} {B : V →ₗ[K] W} {M : Submodule K U} {j : M →ₗ[K] V}
variable {f : U →ₗ[K] V}

structure Lifts (A : U →ₗ[K] W) (B : V →ₗ[K] W) {M : Submodule K U}
    (j : M →ₗ[K] V) (f : U →ₗ[K] V) : Prop where
  over : ∀ x, B (f x) = A x
  agrees : ∀ x : M, f x = j x

theorem start (hb : Function.Surjective B) (he : ∀ x : M, B (j x) = A x) :
    ∃ f, Lifts A B j f := by
  obtain ⟨g,hg⟩ := exists_extend j
  obtain ⟨s,hs⟩ := B.exists_rightInverse_of_surjective (range_eq_top.mpr hb)
  have hs' (w) : B (s w) = w := LinearMap.congr_fun hs w
  have hg' (x : M) : g x = j x := LinearMap.congr_fun hg x
  refine ⟨g + s.comp (A - B.comp g),?_,?_⟩
  · intro x
    simp only [add_apply,comp_apply,sub_apply,map_add,hs',add_sub_cancel]
  · intro x
    simp only [add_apply,comp_apply,sub_apply,hg',he,sub_self,map_zero,add_zero]

theorem Lifts.new_point (h : Lifts A B j f) (ha : Function.Surjective A)
    (hf : ¬ Function.Surjective f) : ∃ y, B y = 0 ∧ y ∉ range f := by
  by_contra! hn
  apply hf
  intro v
  obtain ⟨u,hu⟩ := ha (B v)
  obtain ⟨z,hz⟩ := hn (v - f u) (by rw [map_sub,h.over,hu,sub_self])
  exact ⟨z + u,by rw [map_add,hz,sub_add_cancel]⟩

theorem Lifts.improve (h : Lifts A B j f) (ha : Function.Surjective A)
    (hj : Function.Injective j) (hs : ¬ Function.Surjective f)
    (hi : ¬ Function.Injective f) :
    ∃ g, Lifts A B j g ∧ range f < range g := by
  rw [injective_iff_map_eq_zero] at hi
  push_neg at hi
  obtain ⟨x,hx,h0⟩ := hi
  have hm : x ∉ M := by
    intro hm
    have he : (⟨x,hm⟩ : M) = 0 :=
      hj (by rw [← h.agrees,map_zero]; exact hx)
    exact h0 (congrArg Subtype.val he)
  obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hm
  obtain ⟨y,hy,hout⟩ := h.new_point ha hs
  let g := f + l.smulRight ((l x)⁻¹ • y)
  have hg (z) : g z = f z + l z • (l x)⁻¹ • y := rfl
  have he : g x = y := by rw [hg,hx,zero_add,smul_inv_smul₀ hl]
  have hy' : y ∈ range g := ⟨x,he⟩
  refine ⟨g,⟨fun z ↦ ?_,fun z ↦ ?_⟩,lt_of_le_not_ge ?_ (fun H ↦ hout (H hy'))⟩
  · simp [hg,map_add,h.over,hy]
  · have hz : l z = 0 := hk z.property
    rw [hg,h.agrees,hz,zero_smul,add_zero]
  · rintro _ ⟨z,rfl⟩
    have hz := (range g).sub_mem (mem_range_self g z)
      ((range g).smul_mem (l z) ((range g).smul_mem (l x)⁻¹ hy'))
    rwa [hg,add_sub_cancel_right] at hz

end FiniteHilbert.LinearLift
