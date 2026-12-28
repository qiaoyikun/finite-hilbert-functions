import FiniteHilbert.OrthogonalDimensionBound

/-! Locate a nonzero radical vector in the larger of two orthogonal subspaces. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Kronecker

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
variable {v : U} {B : U →ₗ[ℂ] Dual ℂ U}
variable {I J : Submodule ℂ U}

theorem radical_inside (hs : ∀ x y, B x y = B y x)
    (ho : ∀ x ∈ I, ∀ y ∈ J, B x y = 0) (hj : J ≤ I)
    (hd : finrank ℂ U ≤ finrank ℂ I + finrank ℂ J) (hk : ker B ≠ ⊥) :
    ∃ v ∈ I, v ≠ 0 ∧ B v = 0 := by
  by_contra hh
  have hi : Function.Injective (B.domRestrict I) := by
    rw [← ker_eq_bot,ker_eq_bot']
    exact fun x hx ↦ Subtype.ext (Classical.byContradiction fun h ↦ hh ⟨x.val,x.property,h,hx⟩)
  have he : J = J ⊔ ker B := Submodule.eq_of_le_of_finrank_le le_sup_left
    (Nat.le_of_add_le_add_left ((orthogonal_radical_bound hs ho hi).trans hd))
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hl : ker B ≤ J := le_sup_right.trans he.ge
  exact hh ⟨v,hj (hl hv),hn,hv⟩

end FiniteHilbert.Segre.Kronecker
