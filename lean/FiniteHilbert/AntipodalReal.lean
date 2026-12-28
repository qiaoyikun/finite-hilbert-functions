import FiniteHilbert.Antipodal
import FiniteHilbert.FormBaseChange
import FiniteHilbert.RealBase

/-! Real field of moduli and failure of both real forms. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

abbrev conjugation := Complex.conjAe.toRingEquiv

theorem conjugation_fixes : Fixes realBase ∅ conjugation :=
  ⟨by rintro _ ⟨r,rfl⟩; exact Complex.conj_ofReal r,fun _ hz ↦ hz.elim⟩

theorem conjugation_excludes : ExcludesMinusOne conjugation := by
  intro z he
  change z * (starRingEnd ℂ) z = -1 at he
  rw [Complex.mul_conj] at he
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] at hr
  exact (not_le_of_gt (show (-1 : ℝ) < 0 by norm_num)) (hr ▸ Complex.normSq_nonneg z)

theorem Antipodal.real_moduli (h : Antipodal conjugation u) (hd : 2 ≤ d) :
    moduliField realBase ((relationDiagram hd).map u) = realBase := by
  apply le_antisymm _ (base_le_moduliField _ _)
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  rcases fixes_real hσ with rfl|rfl
  · rfl
  exact (h.moduli hd conjugation_fixes).1 z hz

theorem Antipodal.no_real (h : Antipodal conjugation u) (hu : TrivialSymmetry u)
    (hs : 3 ≤ distinct u) (hd : 2 ≤ d) :
    ¬ HasForm ℝ ((relationDiagram hd).map u) ∧ ¬ HasForm ℝ ((outputDiagram hd).map u) := by
  simp only [fieldRange_iff ℝ]
  exact h.no_model conjugation_excludes hu hs conjugation_fixes hd

end FiniteHilbert.BinaryForms.Ordered
