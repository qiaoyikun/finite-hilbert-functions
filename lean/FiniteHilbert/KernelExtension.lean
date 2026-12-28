import FiniteHilbert.CrossCombinations
import FiniteHilbert.ConjugateLaw

/-! Extend a map on the kernel by prescribing the values at chosen coordinate lifts. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem combine_basis (v : Fin k → E) (i : Fin k) : combine v (basisVector i) = v i := by
  change ∑ j, (basisVector i j) • v j = _
  rw [Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hj
    simp [basisVector,Pi.single_apply,hj]
  simp

theorem extend_values (hY : ∀ i, β (Y i) = basisVector i) (F : Vec n →ₗ[ℂ] E)
    (v : Fin k → E) :
    ∃ G : Vec n →ₗ[ℂ] E, (∀ x, β x = 0 → G x = F x) ∧ ∀ i, G (Y i) = v i := by
  refine ⟨F + (combine fun i ↦ v i - F (Y i)).comp β,?_,?_⟩
  · intro x hx
    simp only [LinearMap.add_apply,LinearMap.comp_apply,hx,map_zero,add_zero]
  intro i
  rw [LinearMap.add_apply,LinearMap.comp_apply,hY,combine_basis,add_sub_cancel]

theorem lift_ext (hY : ∀ i, β (Y i) = basisVector i) {F G : Vec n →ₗ[ℂ] E}
    (hk : ∀ x, β x = 0 → F x = G x) (hb : ∀ i, F (Y i) = G (Y i)) :
    F = G := by
  apply LinearMap.ext
  intro x
  let y := ∑ i, β x i • Y i
  have hy : β y = β x := by
    simpa only [y,map_sum,map_smul,hY] using Parameters.sum_basis (β x)
  have he : F y = G y := by simp only [y,map_sum,map_smul,hb]
  have h := hk (x-y) (by rw [map_sub,hy,sub_self])
  rwa [map_sub,map_sub,he,sub_left_inj] at h

end FiniteHilbert.Segre.Compression
