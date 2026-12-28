import FiniteHilbert.TensorEquivalence
import FiniteHilbert.StringCurves

/-! Passing directly from polynomial bilinear products to the order on classes. -/
noncomputable section
open HilbertModality Filter
namespace FiniteHilbert.SymSq

variable {n q : ℕ} {a b : Classes [1,n,q]} {F : ℂ → Projection n q}

def Arc (F : ℂ → Projection n q) :=
  ∀ x y i, ScalarCurve fun t ↦ tensor (F t) x y i

theorem Arc.poly (hp : Arc F) : PolynomialCurve (fun t ↦ law (F t)) := by
  intro j
  obtain ⟨u,hu⟩ := Quad.law_poly n q j
  have he (i : Quad.Index n q) : ScalarCurve (fun t ↦ entries (F t) i) := by
    obtain ⟨i,k⟩ := i
    induction i using Sym2.ind with
    | _ r s =>
      simp only [entries,← mul_basis,← tensor_apply]
      exact hp _ _ _
  obtain ⟨v,hv⟩ := eval_curve (fun t ↦ entries (F t)) he u
  exact ⟨v,fun t ↦ (hu _).trans (hv t)⟩

theorem Arc.le (hp : Arc F) (h : ∀ᶠ t in cofinite, law (F t) ∈ orbit a)
    {z : ℂ} (hz : law (F z) ∈ orbit b) : b ≤ a :=
  orbit_closure_invariant (closure_of_curve hp.poly h z) (lawOrbit_symm hz)

theorem Arc.zero (hp : Arc F) (h : ∀ t, t ≠ 0 → law (F t) ∈ orbit a)
    (hz : law (F 0) ∈ orbit b) : b ≤ a :=
  hp.le ((eventually_cofinite_ne 0).mono h) hz

end FiniteHilbert.SymSq
