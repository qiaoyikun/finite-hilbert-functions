import FiniteHilbert.QuadraticArcs
import FiniteHilbert.PencilEvaluation

/-! A regular special fiber makes the first member regular cofinitely. -/
noncomputable section
open HilbertModality Module Filter FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Deformation

variable {n : ℕ} {A : ℂ → Projection n 2}

theorem leading_curve (ha : Arc A) : ScalarCurve fun t ↦ leading n (law (A t)) := by
  obtain ⟨p,hp⟩ := leading_poly n
  obtain ⟨q,hq⟩ := eval_curve (fun t ↦ lawCoordinates (law (A t))) ha.poly p
  exact ⟨q,fun t ↦ (hp _).trans (hq t)⟩

theorem regular_often (ha : Arc A) (h0 : Regular (tensor (A 0)) first) :
    ∀ᶠ t in cofinite, Regular (tensor (A t)) first := by
  obtain ⟨p,hp⟩ := leading_curve ha
  dsimp only at hp
  have hn : p ≠ 0 := by
    intro he
    exact (leading_iff.mpr h0) (by rw [hp,he,Polynomial.eval_zero])
  have hh : ∀ᶠ t in cofinite, ¬p.IsRoot t := by
    rw [eventually_cofinite]
    simpa using Polynomial.finite_setOf_isRoot hn
  exact hh.mono fun t ht ↦ leading_iff.mp (by rw [hp]; exact ht)

end FiniteHilbert.Segre.Deformation
