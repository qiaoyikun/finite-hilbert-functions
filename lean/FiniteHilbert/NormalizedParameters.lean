import HilbertModality.FiberCells
import HilbertModality.ExtraOrbit

/-!
# Dimension bounds from normalized parameters

Separate one nonzero coordinate by covering the normalized values with
coordinate hyperplanes. The parameter set need not be constructible.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {Ω ι : Type} {x : Ω → ι → ℂ}

theorem one_coordinate [Fintype ι] (i : ι) :
    affineDim {z : ι → ℂ | z i = 1} ≤ natDim (Fintype.card ι - 1) := by
  classical
  let S := {z : ι → ℂ // z i = 1}
  let y (z : S) (j : {k // k ≠ i}) := z.val j.val
  have hp (j : ι) : PolyOn y (fun z ↦ z.val j) := by
    by_cases h : j = i
    · subst j
      exact (PolyOn.const _ 1).congr fun z ↦ z.property.symm
    exact PolyOn.coord y ⟨j,h⟩
  have hr : {z : ι → ℂ | z i = 1} = Set.range (fun z : S ↦ z.val) :=
    by ext z; exact ⟨fun h ↦ ⟨⟨z,h⟩,rfl⟩,fun ⟨w,hw⟩ ↦ hw ▸ w.property⟩
  rw [hr]
  refine (affineDim_param_le (x := fun z : S ↦ z.val) hp).trans
    ((affineDim_mono (Set.subset_univ _)).trans ?_)
  rw [Extra.univ_dim]
  exact natDim_le_natDim.mpr (by
    have hl : Fintype.card {k // k ≠ i} < Fintype.card ι :=
      Fintype.card_subtype_lt (x := i) (fun h ↦ h rfl)
    omega)

theorem normalized_parameters [Fintype ι] (h : ∀ t, ∃ i, x t i = 1) :
    affineDim (Set.range x) ≤ natDim (Fintype.card ι - 1) := by
  have hs : Set.range x ⊆ ⋃ i, {z : ι → ℂ | z i = 1} := by
    rintro _ ⟨t,rfl⟩
    exact Set.mem_iUnion.mpr (h t)
  exact (affineDim_mono hs).trans (affineDim_iUnion_le one_coordinate)

end FiniteHilbert.Presentation
