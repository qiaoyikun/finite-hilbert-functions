import FiniteHilbert.FullProjection
import FiniteHilbert.IndependentTuples

/-!
# Dimension of the conjugates of a finite tuple

Take a rational finite projection of the Zariski closure onto as many
coordinates as its dimension. Any relation on the projected tuple holds
on its whole orbit, and fullness makes that relation zero.
-/

noncomputable section
open MvPolynomial HilbertModality FiniteHilbert.Projection
namespace FiniteHilbert.Parameters

variable {ι : Type} (k : Subfield ℂ)

theorem values_rank_le [Fintype ι] {m : ℕ} (P : Fin m → ι → ℚ) (x : ι → ℂ) :
    trSize k (Set.range (values P x)) ≤ trSize k (Set.range x) := by
  apply trSize_le_of_subset k (Set.finite_range x)
  rintro _ ⟨i,rfl⟩
  exact (fieldOf k (Set.range x)).sum_mem fun j _ ↦
    mul_mem (SubfieldClass.ratCast_mem _ _) (subset_fieldOf k _ (Set.mem_range_self j))

theorem conjugates_stable (x : ι → ℂ) : Stable k ∅ (conjugates k x) := by
  rintro σ hσ _ ⟨τ,hτ,rfl⟩
  exact ⟨_,hτ.trans hσ,rfl⟩

theorem closure_dimension (S : Set (ι → ℂ)) :
    affineDim (zeroLocus (vanishingIdeal S)) = affineDim S := by
  have he : vanishingIdeal (zeroLocus (vanishingIdeal S)) = vanishingIdeal S := by
    ext p
    exact ⟨fun hp ↦ mem_vanishingIdeal_iff.mpr fun x hx ↦
      mem_vanishingIdeal_iff.mp hp x (zeroLocus_vanishingIdeal_le _ hx),
      fun hp ↦ mem_vanishingIdeal_iff.mpr fun _ hx ↦ mem_zeroLocus_iff.mp hx p hp⟩
  rw [affineDim,he,affineDim]

theorem conjugates_dimension [Fintype ι] (x : ι → ℂ) :
    affineDim (conjugates k x) = natDim (trSize k (Set.range x)) := by
  let T := zeroLocus (vanishingIdeal (conjugates k x))
  have ht := (conjugates_stable k x).defined_closure
  have hx : x ∈ T := zeroLocus_vanishingIdeal_le _ (mem_conjugates k x)
  rw [← closure_dimension]
  refine le_antisymm ?_ (ht.stable.point_bound ht.constructible hx)
  obtain ⟨m,hd⟩ := Fibers.affine_nat (show T.Nonempty from ⟨x,hx⟩)
  obtain ⟨P,hP⟩ := (finite_projection_iff ht.constructible m).mp hd.le
  have hi : AlgebraicIndependent k (values P x) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply values_equation P ((hP.dim (values_graph P) ht.constructible).trans hd)
    rintro _ ⟨σ,hσ,rfl⟩
    have he : values P (σ ∘ x) = σ ∘ values P x := by
      funext i
      simp only [values,Function.comp_apply,map_sum,map_mul,map_ratCast]
    rw [he,eval_over_twist hσ,hp,map_zero]
  exact hd.le.trans (natDim_le_natDim.mpr
    (((tuple_rank_iff k _).mpr hi).symm.le.trans (values_rank_le k P x)))

end FiniteHilbert.Parameters
