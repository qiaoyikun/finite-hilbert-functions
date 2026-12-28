import FiniteHilbert.OperatorField

/-!
# A rank drop on an invariant image

On any nonzero image commuting with D, an eigenvalue of D can be
chosen so that another factor D-t strictly reduces the rank.
-/
noncomputable section
open Module
namespace FiniteHilbert.Coordinates

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A D : Module.End ℂ V}

theorem image_eigenvalue (h : ∀ v, A (D v) = D (A v))
    (hp : 0 < finrank ℂ (LinearMap.range A)) :
    ∃ t : ℂ, D.HasEigenvalue t ∧
      0 < finrank ℂ (LinearMap.range A ⊓ LinearMap.ker (D - t • 1) : Submodule ℂ V) := by
  let S := LinearMap.range A
  have hs : ∀ v ∈ S, D v ∈ S := by
    rintro _ ⟨v,rfl⟩
    exact ⟨D v,h v⟩
  letI : Nontrivial S := Module.finrank_pos_iff.mp hp
  let f : Module.End ℂ S := D.restrict hs
  obtain ⟨t,ht⟩ := f.exists_eigenvalue
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  have he : D v.val = t • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hn : v.val ≠ 0 := fun h0 ↦ hv.2 (Subtype.ext h0)
  have hm : v.val ∈ D.eigenspace t := Module.End.mem_eigenspace_iff.mpr he
  refine ⟨t,Module.End.hasEigenvalue_of_hasEigenvector (x := v.val) ⟨hm,hn⟩,?_⟩
  rw [← Module.End.eigenspace_def,Module.finrank_pos_iff,Submodule.nontrivial_iff_ne_bot]
  exact fun heq ↦ hn (show v.val ∈ (⊥ : Submodule ℂ V) from
    heq ▸ (show v.val ∈ S ⊓ D.eigenspace t from ⟨v.property,hm⟩))

theorem drop_rank (h : ∀ v, A (D v) = D (A v))
    (hp : 0 < finrank ℂ (LinearMap.range A)) :
    ∃ t : ℂ, D.HasEigenvalue t ∧
      finrank ℂ (LinearMap.range ((D-t • 1).comp A)) < finrank ℂ (LinearMap.range A) ∧
      finrank ℂ (LinearMap.range A) ≤
        finrank ℂ (LinearMap.range ((D-t • 1).comp A)) + finrank ℂ (D.eigenspace t) := by
  obtain ⟨t,ht,he⟩ := image_eigenvalue h hp
  refine ⟨t,ht,?_⟩
  rw [LinearMap.range_comp,Module.End.eigenspace_def]
  have hx := Transport.image_rank (D-t • 1) (LinearMap.range A)
  have hy : finrank ℂ (LinearMap.range A ⊓ LinearMap.ker (D-t • 1) : Submodule ℂ V) ≤
      finrank ℂ (LinearMap.ker (D-t • 1)) := Submodule.finrank_mono inf_le_right
  omega

end FiniteHilbert.Coordinates
