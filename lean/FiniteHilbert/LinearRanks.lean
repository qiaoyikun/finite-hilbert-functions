import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Counting independent linear conditions by imposing them in stages. -/

noncomputable section
open Module LinearMap
namespace FiniteHilbert

section
variable {K U V W Z : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem rank_le_of_ker (E : U →ₗ[K] V) (F : U →ₗ[K] W) (h : ker F ≤ ker E) :
    finrank K (range E) ≤ finrank K (range F) := by
  have := Submodule.finrank_mono h
  have := E.finrank_range_add_finrank_ker
  have := F.finrank_range_add_finrank_ker
  omega

theorem rank_prod (F : U →ₗ[K] V) (G : U →ₗ[K] W) :
    finrank K (range (F.prod G)) = finrank K (range F) + finrank K ((ker F).map G) := by
  have hk : ker (G.domRestrict (ker F)) = (ker (F.prod G)).submoduleOf (ker F) := by
    ext x
    rw [ker_prod]
    exact ⟨fun h ↦ ⟨x.property,h⟩,fun h ↦ h.2⟩
  have hr := (G.domRestrict (ker F)).finrank_range_add_finrank_ker
  have hl : ker (F.prod G) ≤ ker F := by rw [ker_prod]; exact inf_le_left
  rw [range_domRestrict,hk,(Submodule.submoduleOfEquivOfLe hl).finrank_eq] at hr
  have := F.finrank_range_add_finrank_ker
  have := (F.prod G).finrank_range_add_finrank_ker
  omega

theorem rank_prod_le (F : U →ₗ[K] V) (G : U →ₗ[K] W) :
    finrank K (range (F.prod G)) ≤ finrank K (range F) + finrank K (range G) := by
  rw [rank_prod]
  apply Nat.add_le_add_left
  apply Submodule.finrank_mono
  rintro _ ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

/-- Count the remaining linear conditions on the solution space of the first ones. -/
theorem rank_by_stages (E : U →ₗ[K] V) (F : U →ₗ[K] W) (G : U →ₗ[K] Z)
    (h : ker F ⊓ ker G ≤ ker E) :
    finrank K (range E) ≤ finrank K (range F) + finrank K ((ker F).map G) := by
  rw [← rank_prod]
  exact rank_le_of_ker _ _ (by rw [ker_prod]; exact h)

omit [FiniteDimensional K U]
variable {I : Type} [Fintype I] [FiniteDimensional K V]

theorem rank_pi_bound (F : U →ₗ[K] (I → V)) (S : I → Submodule K V)
    (h : ∀ x i, F x i ∈ S i) :
    finrank K (range F) ≤ ∑ i, finrank K (S i) := by
  let g : range F →ₗ[K] ((i : I) → S i) :=
    LinearMap.pi fun i ↦ ((LinearMap.proj i).comp (range F).subtype).codRestrict (S i)
      fun x ↦ by
        obtain ⟨x,u,rfl⟩ := x
        exact h u i
  have hi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun he i))
  simpa only [finrank_pi_fintype] using finrank_le_finrank_of_injective hi

theorem rank_bound (F : U →ₗ[K] V) (S : Submodule K V) (h : ∀ u, F u ∈ S) :
    finrank K (range F) ≤ finrank K S := by
  apply Submodule.finrank_mono
  rintro _ ⟨u,rfl⟩
  exact h u

end

end FiniteHilbert
