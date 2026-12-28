import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

/-! Extend independent prescriptions into an arbitrary vector space. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Compression

variable {K E F I : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [Fintype I]

theorem simultaneous_extension {U : I → Submodule K E}
    (hi : ∀ x : I → E, (∀ i, x i ∈ U i) → ∑ i, x i = 0 → ∀ i, x i = 0)
    (f : I → E →ₗ[K] F) :
    ∃ g : E →ₗ[K] F, ∀ i x, x ∈ U i → g x = f i x := by
  classical
  let S (i) := ↥(U i)
  let A := LinearMap.lsum K S K (fun i ↦ (U i).subtype)
  let D := LinearMap.lsum K S K (fun i ↦ (f i).comp (U i).subtype)
  have ha : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have he : ∑ i, (x i).val = (0 : E) := by
      simpa only [A,lsum_apply,LinearMap.sum_apply,comp_apply,proj_apply,
        Submodule.subtype_apply] using hx
    exact funext fun i ↦ Subtype.ext (hi _ (fun j ↦ (x j).property) he i)
  obtain ⟨R,hR⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr ha)
  refine ⟨D.comp R,fun i x hx ↦ ?_⟩
  let y : (i : I) → S i := Pi.single i ⟨x,hx⟩
  have hy : A y = x := LinearMap.lsum_piSingle ..
  have hz : R x = y := by rw [← hy]; exact LinearMap.congr_fun hR y
  rw [LinearMap.comp_apply,hz]
  exact LinearMap.lsum_piSingle ..

end FiniteHilbert.Segre.Compression
