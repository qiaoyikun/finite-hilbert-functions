import FiniteHilbert.InvariantPlaneCost
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues under coefficient automorphisms

Eigenvalues of a linear operator defined over a field of coefficients
are algebraic over those coefficients. This follows by permuting its
finite spectrum.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {k : Subfield ℂ} {B : Set ℂ} {D A : Module.End ℂ V} {σ : ℂ ≃+* ℂ}

omit [FiniteDimensional ℂ V] in
theorem scalar_action (σ : ℂ ≃+* ℂ) (t : ℂ) (v : V) :
    C.act σ (t • v) = σ t • C.act σ v := by
  apply C.injective
  funext l
  simp only [C.coord,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

omit [FiniteDimensional ℂ V] in
theorem nonzero (σ : ℂ ≃+* ℂ) {v : V} (hv : v ≠ 0) : C.act σ v ≠ 0 := by
  intro h
  apply hv
  apply C.injective
  funext i
  have hi := C.coord σ v i
  rw [h,map_zero,Pi.zero_apply] at hi
  rw [map_zero,Pi.zero_apply]
  exact σ.injective (hi.symm.trans (map_zero σ).symm)

theorem eigen_field (h : ∀ σ, Fixes k B σ → C.commutes D σ)
    {t : ℂ} (ht : D.HasEigenvalue t) : t ∈ fieldOf k B := by
  apply algebraic_of_finite D.finite_spectrum
  intro σ hσ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := C.act σ v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,C.nonzero σ hv.2⟩
  rw [← h σ hσ v,hv.apply_eq_smul,C.scalar_action]

omit [FiniteDimensional ℂ V] in
theorem shift_commutes (h : C.commutes D σ) {t : ℂ} (ht : σ t = t) :
    C.commutes (D - t • 1) σ := by
  intro v
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    C.sub,C.scalar_action,h v,ht]

end FiniteHilbert.Coordinates.Transport
