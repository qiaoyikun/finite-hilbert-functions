import FiniteHilbert.ImproveLift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Extending a partial isomorphism over a fixed quotient. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.LinearLift

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {A : U →ₗ[K] W} {B : V →ₗ[K] W} {M : Submodule K U} {j : M →ₗ[K] V}
variable {f : U →ₗ[K] V}

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem extend (hd : finrank K U = finrank K V) (ha : Function.Surjective A)
    (hb : Function.Surjective B) (hj : Function.Injective j)
    (he : ∀ x : M, B (j x) = A x) :
    ∃ g : U ≃ₗ[K] V, Lifts A B j g.toLinearMap := by
  classical
  let P (n : ℕ) := ∃ f, Lifts A B j f ∧ finrank K (range f) = n
  obtain ⟨u,hu⟩ := start hb he
  obtain ⟨f,hf,hmax⟩ := Nat.findGreatest_spec (P := P) u.finrank_range_le ⟨u,hu,rfl⟩
  have hi : Function.Injective f := by
    by_contra hn
    have hs := mt (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hn
    obtain ⟨g,hg,hlt⟩ := hf.improve ha hj hs hn
    have hl : finrank K (range f) < finrank K (range g) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [hmax] at hl
    exact Nat.findGreatest_is_greatest hl g.finrank_range_le ⟨g,hg,rfl⟩
  exact ⟨LinearEquiv.ofBijective f
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,hf⟩

theorem on_image {T : End K U} {S : End K V} (hd : finrank K U = finrank K V)
    (e : range T ≃ₗ[K] range S)
    (he : ∀ x : range T, S.rangeRestrict (e x) = e (T.rangeRestrict x)) :
    ∃ g : U ≃ₗ[K] V, ∀ x, g (T x) = S (g x) := by
  let A := e.toLinearMap.comp T.rangeRestrict
  let j := (range S).subtype.comp e.toLinearMap
  have ha : Function.Surjective A := e.surjective.comp (range_eq_top.mp T.range_rangeRestrict)
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  obtain ⟨g,hg⟩ := extend hd ha (range_eq_top.mp S.range_rangeRestrict) hj he
  refine ⟨g,fun x ↦ ?_⟩
  exact (hg.agrees (T.rangeRestrict x)).trans (congrArg Subtype.val (hg.over x)).symm

end FiniteHilbert.LinearLift
