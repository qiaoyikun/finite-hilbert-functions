import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! The tower law for nested intermediate fields, keeping the relative
field as an intermediate field of the same ambient extension. -/
namespace FiniteHilbert.Descent
open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {F E : IntermediateField K Ω}

theorem tower_degree (h : F ≤ E) :
    Module.finrank K F * Module.finrank F (extendScalars h) = Module.finrank K E := by
  letI := (inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Module.finrank_mul_finrank K F E

private theorem finite_iff {K L R : Type} [Field K] [Field L] [Field R]
    [Algebra K L] [Algebra L R] [Algebra K R] [IsScalarTower K L R] :
    FiniteDimensional K R ↔ FiniteDimensional K L ∧ FiniteDimensional L R := by
  constructor
  · intro h
    exact ⟨FiniteDimensional.left K L R,FiniteDimensional.right K L R⟩
  rintro ⟨_,_⟩
  exact Module.Finite.trans L R

theorem tower_finite (h : F ≤ E) :
    FiniteDimensional K E ↔ FiniteDimensional K F ∧ FiniteDimensional F (extendScalars h) := by
  letI := (inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact finite_iff (K := K) (L := F) (R := E)

end FiniteHilbert.Descent
