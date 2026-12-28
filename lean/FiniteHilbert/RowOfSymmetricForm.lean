import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Use reflexivity to identify the row space of a possibly degenerate symmetric form. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Compression

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

theorem row_iff {D : E →ₗ[K] Dual K E} (hs : ∀ u v, D u v = D v u) (f : Dual K E) :
    (∃ x, D x = f) ↔ ∀ u, D u = 0 → f u = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ u hu
    rw [hs,hu,LinearMap.zero_apply]
  intro h
  have hr : f ∈ LinearMap.range D.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨g,rfl⟩ := hr
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K E).surjective g
  exact ⟨x,LinearMap.ext (fun y ↦ hs x y)⟩

end FiniteHilbert.Segre.Compression
