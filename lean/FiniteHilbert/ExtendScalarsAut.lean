import FiniteHilbert.ComplexRank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Extending isomorphisms of polynomial rings inside ℂ

Isomorphisms between polynomial rings on transcendence bases lift to
the algebraic closure. We use this both for changing coefficients and
for matching two bases.
-/

noncomputable section
namespace FiniteHilbert.Parameters

open MvPolynomial

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra R ℂ]

theorem extend_polynomial_equiv {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w)
    (e : MvPolynomial ι R ≃+* MvPolynomial κ R) :
    ∃ σ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι R, σ (aeval v p) = aeval w (e p) := by
  let S := Algebra.adjoin R (Set.range v)
  let T := Algebra.adjoin R (Set.range w)
  let f := hv.1.aevalEquiv.toRingEquiv
  let g := hw.1.aevalEquiv.toRingEquiv
  let a : S ≃+* T := (f.symm.trans e).trans g
  letI : IsAlgClosure S ℂ := ⟨inferInstance,hv.isAlgebraic⟩
  letI : IsAlgClosure T ℂ := ⟨inferInstance,hw.isAlgebraic⟩
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ a
  have he (x : S) : σ (algebraMap S ℂ x) = algebraMap T ℂ (a x) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ a x
  have hf (p) : algebraMap S ℂ (f p) = aeval v p := hv.1.algebraMap_aevalEquiv _
  have hg (p) : algebraMap T ℂ (g p) = aeval w p := hw.1.algebraMap_aevalEquiv _
  refine ⟨σ,fun p ↦ ?_⟩
  rw [← hf,he,← hg]
  change algebraMap T ℂ (g (e (f.symm (f p)))) = _
  rw [f.symm_apply_apply]

theorem extend_coefficients {K : Type} [Field K] [Algebra K ℂ] (e : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (e x) := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨σ,hσ⟩ := extend_polynomial_equiv hT hT (mapEquiv T e)
  exact ⟨σ,fun x ↦ by simpa using hσ (C x)⟩

theorem match_basis {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) (p : ι ≃ κ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x : R, σ (algebraMap R ℂ x) = algebraMap R ℂ x) ∧
      ∀ i, σ (v i) = w (p i) := by
  obtain ⟨σ,hσ⟩ := extend_polynomial_equiv hv hw (renameEquiv R p).toRingEquiv
  refine ⟨σ,fun x ↦ ?_,fun i ↦ ?_⟩
  · simpa using hσ (C x)
  simpa using hσ (X i)

end FiniteHilbert.Parameters
