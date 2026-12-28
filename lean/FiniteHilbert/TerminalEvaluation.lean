import FiniteHilbert.TerminalPowers
import FiniteHilbert.TerminalForms
import FiniteHilbert.SymmetricSquare

/-!
# Evaluating a power of a linear form

The coordinate pairing and transpose are the ones used in degree two.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Terminal

variable {H K : HF} {m n : ℕ}

theorem eval_linear (x y : Vec n) :
    MvPolynomial.aeval y (linearForm x) = SymSq.dual n x y := by
  conv_rhs => rw [← expand x]
  simp only [linearForm,map_sum,map_smul,MvPolynomial.aeval_X,LinearMap.sum_apply,
    LinearMap.smul_apply,SymSq.dual_basis]

theorem sample_power (x y : Vec (embDim H)) :
    sample (H := H) y (purePower H x) = (SymSq.dual _ x y) ^ lastDegree H := by
  change MvPolynomial.aeval y (part (le_refl (lastDegree H))
    (lin H x ^ lastDegree H)) = _
  have hh : (linearForm x ^ lastDegree H).IsHomogeneous (lastDegree H) := by
    simpa only [one_mul] using (linearForm_homogeneous x).pow (lastDegree H)
  rw [← linearForm_proj,← map_pow,part_proj,
    MvPolynomial.homogeneousComponent_of_mem hh,if_pos rfl,map_pow,eval_linear]

def identifyVec (h : n = m) : Vec n ≃ₗ[ℂ] Vec m := by
  cases h
  exact LinearEquiv.refl _ _

theorem letters_symm (h : n = m) : (identifyVec h).symm = identifyVec h.symm := by
  cases h
  rfl

theorem letters_dual (h : n = m) (x : Vec n) (y : Vec m) :
    SymSq.dual m (identifyVec h x) y = SymSq.dual n x (identifyVec h.symm y) := by
  cases h
  rfl

namespace Paired
variable (h : Paired H K)

theorem eval_power (x : Vec (embDim H)) (y : Vec (embDim K)) :
    sample (identifyVec h.letters x) (purePower K y) =
      sample (identifyVec h.letters.symm y) (purePower H x) := by
  rw [sample_power,sample_power,SymSq.dual_symm,letters_dual,h.degree]

theorem row (z : W H) : ∃ φ : Dual ℂ (W K), ∀ y, φ (purePower K y) =
    sample (identifyVec h.letters.symm y) z := by
  have hz : z ∈ Submodule.span ℂ (Set.range (purePower H)) := by rw [power_span]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨sample (identifyVec h.letters x),h.eval_power x⟩
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun z ↦ by rw [map_add,LinearMap.add_apply,hf,hg]⟩
  | smul c x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨c • f,fun z ↦ by rw [map_smul,LinearMap.smul_apply,hf]⟩

end Paired

end FiniteHilbert.Terminal
