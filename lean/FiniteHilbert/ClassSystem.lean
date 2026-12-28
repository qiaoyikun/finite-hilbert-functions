import FiniteHilbert.PolynomialCriterion
import FiniteHilbert.RationalClasses

/-!
# Simultaneous rational formulas on the parameter space

The class polynomial and every coefficient of its polynomial inverse
come from one finite partition of parameter space, independent of the
choice of a root.
-/

noncomputable section
open HilbertModality FiniteHilbert.Projection FiniteHilbert.Codes
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m N : ℕ} (p : LinearParameters H m)

def classData (N : ℕ) (u : Fin m → ℂ) :=
  Codes.system (p.code_finite u) N

theorem fibre_codes (u : Fin m → ℂ) :
    Codes.fibre (Set.range code) (values p.rows) u = code '' p.fibre u :=
  linearCode_fibre _ _ _

theorem fibre_defined :
    DefinedOver ⊥ (Fibers.graph fun u ↦ code '' p.fibre u) := by
  simp_rw [← p.fibre_codes]
  exact p.codeFibre_defined ⊥

theorem codes_size (u : Fin m → ℂ) :
    (Codes.fibre (Set.range code) (values p.rows) u).ncard = (p.fibre u).ncard := by
  rw [p.fibre_codes,Set.ncard_image_of_injective _ code_injective]

theorem classData_rational (hb : ∀ u, (p.fibre u).ncard ≤ N) :
    PiecewiseRational ⊥ (fun u ↦ {p.classData N u}) := by
  exact system_rational (p.codeFibre_defined ⊥) p.code_finite (fun u ↦ (p.codes_size u).trans_le (hb u))

theorem classData_spec (u : Fin m → ℂ) (hb : (p.fibre u).ncard ≤ N) :
    Describes (p.classData N u) (code '' p.fibre u) ∧
    rootPolynomial (p.classData N u) = p.polynomial u ∧
    ∀ a ∈ p.fibre u, output (p.classData N u) (p.lastValue a) = code a := by
  have h := (p.codes_size u).trans_le hb
  rw [← p.fibre_codes]
  refine ⟨system_describes (p.code_finite u) h,root_system (p.code_finite u) h,?_⟩
  intro a ha
  change p.project a = u at ha
  rw [classData,output_system _ h,lastValue,ha]
  exact recover_linear _ ⟨Set.mem_range_self _,ha⟩

theorem class_system :
    ∃ (N : ℕ) (c : (Fin m → ℂ) → DataIndex (Box (radicalDim H)) N → ℂ),
      PiecewiseRational ⊥ (fun u ↦ {c u}) ∧ ∀ u,
        Describes (c u) (code '' p.fibre u) ∧
        rootPolynomial (c u) = p.polynomial u ∧
        ∀ a ∈ p.fibre u, output (c u) (p.lastValue a) = code a := by
  obtain ⟨N,hN⟩ := p.uniform
  exact ⟨N,p.classData N,p.classData_rational hN,fun u ↦ p.classData_spec u (hN u)⟩

end FiniteHilbert.Parameters.LinearParameters
