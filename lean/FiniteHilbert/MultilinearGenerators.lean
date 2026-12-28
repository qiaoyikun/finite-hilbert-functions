import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Test a multilinear map against a submodule on any generating set. -/
namespace FiniteHilbert.PencilIndex

theorem on_span {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Fintype ι]
    (f : MultilinearMap R (fun _ : ι ↦ M) N)
    (S : Set M) (D : Submodule R N)
    (h : ∀ u : ι → M, (∀ i, u i ∈ S) → f u ∈ D)
    (u : ι → M) (hu : ∀ i, u i ∈ Submodule.span R S) : f u ∈ D := by
  classical
  suffices ∀ s : Finset ι, ∀ v : ι → M, (∀ i, v i ∈ Submodule.span R S) →
      (∀ i ∉ s, v i ∈ S) → f v ∈ D from
    this Finset.univ u hu (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    exact h v fun i ↦ hv i (by simp)
  | @insert i s _ ih =>
    intro v hv he
    have hs : Submodule.span R S ≤ D.comap (f.toLinearMap v i) := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [SetLike.mem_coe,Submodule.mem_comap,MultilinearMap.toLinearMap_apply]
      apply ih
      · intro j
        by_cases hij : j = i
        · subst j; rw [Function.update_self]; exact Submodule.subset_span hx
        rw [Function.update_of_ne hij]
        exact hv j
      intro j hj
      by_cases hij : j = i
      · subst j; rw [Function.update_self]; exact hx
      rw [Function.update_of_ne hij]
      exact he j (by simp [hij,hj])
    have hh := hs (hv i)
    rwa [Submodule.mem_comap,MultilinearMap.toLinearMap_apply,Function.update_eq_self] at hh

end FiniteHilbert.PencilIndex
