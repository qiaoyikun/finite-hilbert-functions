import FiniteHilbert.QuadraticImages
import FiniteHilbert.QuotientProbes
import FiniteHilbert.InvariantPlaneCost

/-!
# Ranks after removing one or two eigenvalues

A shift by a nonzero eigenvalue leaves the opposite eigenspace
intact. Under the zero shift the next kernel can only decrease.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}

open FiniteHilbert.Coordinates.Transport

variable [FiniteDimensional ℂ V]

theorem restricted_rank (h : Stable A U) :
    finrank ℂ (U.map A) + nullity (part h) = finrank ℂ U := by
  have he := (send U A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (sends U A),finrank_top] at he
  have hk : LinearMap.ker (send U A) = LinearMap.ker (part h) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff,Subtype.ext_iff]
    rfl
  rwa [hk] at he

theorem restricted_nullity (h : Stable A U) :
    nullity (part h) = finrank ℂ (U ⊓ LinearMap.ker A : Submodule ℂ V) :=
  Nat.add_left_cancel ((restricted_rank h).trans (image_rank A U).symm)

theorem shifted_rank (h : Stable A U) (a : ℂ) :
    finrank ℂ (U.map (factor A a)) + nullity (factor (part h) a) = finrank ℂ U := by
  have hf : Stable (factor A a) U := fun x hx ↦ h.shift a ⟨x,hx,rfl⟩
  have he : part hf = factor (part h) a := LinearMap.ext fun _ ↦ rfl
  rw [← he]
  exact restricted_rank hf

theorem shifted_nullity (h : Stable A U) (a : ℂ) :
    nullity (factor (part h) a) =
      finrank ℂ (U ⊓ LinearMap.ker (factor A a) : Submodule ℂ V) :=
  Nat.add_left_cancel ((shifted_rank h a).trans (image_rank (factor A a) U).symm)

theorem nullity_decreases (h : Stable A U) :
    nullity (part h.image) ≤ nullity (part h) := by
  rw [restricted_nullity,restricted_nullity]
  exact Submodule.finrank_mono (inf_le_inf_right _ h.unshifted)

omit [FiniteDimensional ℂ V] in
theorem preserved_kernel (h : Stable A U) (ha : a ≠ 0) :
    U.map (factor A a) ⊓ LinearMap.ker (factor A (-a)) =
      U ⊓ LinearMap.ker (factor A (-a)) := by
  refine le_antisymm (inf_le_inf_right _ (h.shift a)) (le_inf ?_ inf_le_right)
  intro x hx
  have he : A x + a • x = 0 := (neg_apply A a x).symm.trans hx.2
  have hn : -(a+a) ≠ 0 := neg_ne_zero.mpr (by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha)
  apply ((U.map (factor A a)).smul_mem_iff hn).mp
  refine ⟨x,hx.1,?_⟩
  rw [factor_apply,eq_neg_of_add_eq_zero_left he,neg_smul,add_smul]
  abel

theorem paired_rank (h : Stable A U) (ha : a ≠ 0) :
    finrank ℂ ((U.map (factor A a)).map (factor A (-a))) + nullity (factor (part h) (-a)) =
      finrank ℂ (U.map (factor A a)) := by
  have he := shifted_rank (h.shifted a) (-a)
  rw [shifted_nullity,preserved_kernel h ha,← shifted_nullity] at he
  exact he

end FiniteHilbert.Terminal.Quadrics
