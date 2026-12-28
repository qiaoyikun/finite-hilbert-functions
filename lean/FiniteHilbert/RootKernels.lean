import FiniteHilbert.OrderedRoots
import FiniteHilbert.PolynomialLinear
import Mathlib.LinearAlgebra.Determinant

/-!
# Persistence of a nonzero solution of a homogeneous linear system

At a point where the equations are injective, compose them on the
left with a fixed left inverse and take one determinant.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.BinaryForms

variable {d n : ℕ} {S : Set (Vec d)} {x : Vec d}

theorem Limit.test (h : Limit S x) {f : Vec d → ℂ} (hp : PolyOn id f)
    (hz : ∀ y ∈ S, f y = 0) : f x = 0 := by
  obtain ⟨p,hp⟩ := hp
  exact (hp x).trans (h p fun y hy ↦ (hp y).symm.trans (hz y hy))

theorem Limit.kernel {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (h : Limit S x) (L : Vec d → E →ₗ[ℂ] Vec n)
    (hp : ∀ z i, PolyOn id (fun y ↦ L y z i))
    (hs : ∀ y ∈ S, ∃ z, z ≠ 0 ∧ L y z = 0) :
    ∃ z, z ≠ 0 ∧ L x z = 0 := by
  by_contra! he
  have hk : LinearMap.ker (L x) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    by_contra hn
    exact (he z hn) hz
  obtain ⟨g,hg⟩ := (L x).exists_leftInverse_of_injective hk
  let B := finBasis ℂ E
  have hdet : PolyOn id (fun y ↦ LinearMap.det (g.comp (L y))) := by
    simp_rw [← LinearMap.det_toMatrix B]
    apply PolyOn.det
    intro i j
    simp_rw [LinearMap.toMatrix_apply]
    exact polynomial_linear (y := fun y ↦ L y (B j)) (hp (B j)) ((B.coord i).comp g)
  have hz := h.test hdet fun y hy ↦ by
    obtain ⟨z,hz,hL⟩ := hs y hy
    by_contra hn
    apply hz
    apply ((g.comp (L y)).equivOfDetNeZero hn).injective
    rw [map_zero]
    change g (L y z) = 0
    rw [hL,map_zero]
  rw [hg,LinearMap.det_id] at hz
  exact one_ne_zero hz

end FiniteHilbert.BinaryForms
