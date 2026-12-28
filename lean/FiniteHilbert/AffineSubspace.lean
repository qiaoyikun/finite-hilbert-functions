import FiniteHilbert.PolynomialLinear
import HilbertModality.FiberCells
import HilbertModality.ExtraOrbit

/-!
# Dimension of the translate of the image of a linear injection
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

theorem affineDim_injective {V ι : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Finite ι] (a : ι → ℂ)
    (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) :
    affineDim (Set.range (fun v ↦ a - f v)) = natDim (finrank ℂ V) := by
  letI := Fintype.ofFinite ι
  let E := (finBasis ℂ V).equivFun
  let x := fun v ↦ a - f v
  have he : affineDim (Set.range E) = natDim (finrank ℂ V) := by
    rw [E.surjective.range_eq,Extra.univ_dim,Fintype.card_fin]
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  rw [← he]
  apply le_antisymm
  · refine affineDim_param_le (y := E) fun i ↦ ?_
    let L := (LinearMap.proj i).comp (f.comp E.symm.toLinearMap)
    refine ((PolyOn.const _ (a i)).sub (polynomial_linear
      (fun j ↦ PolyOn.coord E j) L)).congr fun t ↦ ?_
    change a i - f (E.symm (E t)) i = a i - f t i
    rw [LinearEquiv.symm_apply_apply]
  refine affineDim_param_le (y := x) fun i ↦ ?_
  let L := (LinearMap.proj i).comp (E.toLinearMap.comp g)
  refine (polynomial_linear (y := fun t ↦ a - x t)
    (fun j ↦ (PolyOn.const _ (a j)).sub (PolyOn.coord x j)) L).congr fun t ↦ ?_
  change E (g (a - (a - f t))) i = E t i
  rw [sub_sub_cancel,show g (f t) = t from DFunLike.congr_fun hg t]

end FiniteHilbert
