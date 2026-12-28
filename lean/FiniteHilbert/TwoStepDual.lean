import FiniteHilbert.ImageHeights

/-!
# Dual functions vanishing on a twice shifted image
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Coordinates FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def twiceShift (D : Module.End ℂ V) (t s : ℂ) : Module.End ℂ V :=
  (D-s • 1).comp (D-t • 1)

def pairDual (D : Module.End ℂ V) (t s : ℂ) : Submodule ℂ (Dual ℂ V) :=
  LinearMap.ker (twiceShift D t s).dualMap

theorem probe_zero {D : Module.End ℂ V} {s t : ℂ} (f : pairDual D t s) (x : V)
    (hx : f.val x = 0) (hd : f.val (D x) = 0) : f.val (D (D x)) = 0 := by
  have he : f.val (twiceShift D t s x) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) x
  simpa only [twiceShift,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,map_smul,hx,hd,smul_zero,sub_zero] using he

theorem probe_dimension [FiniteDimensional ℂ V] (D : Module.End ℂ V) (t s : ℂ) :
    finrank ℂ (pairDual D t s) = finrank ℂ (D.eigenspace t) + remainder D t s := by
  unfold pairDual remainder
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,Module.End.eigenspace_def,
    Module.End.eigenspace_def]
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (twiceShift D t s))
  have ha := Transport.image_rank (D-s • 1) (LinearMap.range (D-t • 1))
  rw [← LinearMap.range_comp] at ha
  have ht := (D-t • 1).finrank_range_add_finrank_ker
  unfold twiceShift at he ⊢
  omega

end FiniteHilbert.Terminal.Quadrics
