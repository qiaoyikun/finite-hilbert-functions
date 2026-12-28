import FiniteHilbert.CubicEquation

/-!
# The dual eigenspace has the same dimension
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

theorem dual_dimension [FiniteDimensional ℂ V] (A : Module.End ℂ V) (t : ℂ) :
    finrank ℂ (Module.End.eigenspace A.dualMap t) = finrank ℂ (A.eigenspace t) := by
  have h : A.dualMap - t • 1 = (A - t • 1).dualMap := by
    ext f x
    simp [LinearMap.dualMap_apply]
  rw [Module.End.eigenspace_def,Module.End.eigenspace_def,h,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  let B := A - t • 1
  exact Nat.add_left_cancel ((Subspace.finrank_add_finrank_dualAnnihilator_eq
    (LinearMap.range B)).trans B.finrank_range_add_finrank_ker.symm)

end FiniteHilbert.Terminal.Cubic
