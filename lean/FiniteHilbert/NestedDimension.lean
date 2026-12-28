import FiniteHilbert.IndependentCoordinates

/-! Compute the dimension left after removing two independent sets of coordinates. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Compression

variable {k n r m : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {J : (Vec k × ℂ) →ₗ[ℂ] Vec n} {β : Vec n →ₗ[ℂ] Vec k}
  {P : Vec n →ₗ[ℂ] Vec k × ℂ}

theorem nested_surjective (hp : ∀ p, P (J p) = p) (hb : Function.Surjective β)
    (hj : ∀ p, β (J p) = 0) : Function.Surjective (P.prod β) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := hb b
  refine ⟨J (a - P x) + x,?_⟩
  change (P (J (a - P x) + x),β (J (a - P x) + x)) = (a,b)
  rw [map_add,map_add,hp,hj,hx,sub_add_cancel,zero_add]

theorem nested_dimension (hp : ∀ p, P (J p) = p) (hb : Function.Surjective β)
    (hj : ∀ p, β (J p) = 0) :
    n = finrank ℂ (LinearMap.ker (P.prod β)) + 2*k + 1 := by
  have h := (P.prod β).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (nested_surjective hp hb hj),finrank_top,finrank_prod,finrank_prod,
    finrank_self,show finrank ℂ (Vec k) = k by simp [Vec],
    show finrank ℂ (Vec n) = n by simp [Vec]] at h
  omega

end FiniteHilbert.Segre.Compression
