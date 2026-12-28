import FiniteHilbert.OddSupport
import FiniteHilbert.ModelCriterion
import FiniteHilbert.RationalForm

/-! Entry tests over every subfield, including the criterion for integer tables. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {d : ℕ} {u : Vec d} {k L : Subfield ℂ} {hd : 2 ≤ d}
  {σ : ℂ ≃+* ℂ} {B : Finset (Vec (d+1))} {P : ℕ → Prop}

open Moments
variable {Y : Grid ℂ}

theorem odd_test (h : ModelTable hd ((relationDiagram hd).map u) ((outputDiagram hd).map u) Y)
    (ho : Odd (Marked.marks u P).card)
    (hc : (Marked.vectors u P).card = (Marked.marks u P).card) :
    FieldTest ((relationDiagram hd).map u) ((outputDiagram hd).map u) Y :=
  h.criterion fun k ↦ odd_descent (hd := hd) (k := k) le_rfl ho hc

theorem odd_integral (h : ModelTable hd ((relationDiagram hd).map u) ((outputDiagram hd).map u) Y)
    (ho : Odd (Marked.marks u P).card)
    (hc : (Marked.vectors u P).card = (Marked.marks u P).card) :
    let M := (algebraMap ℚ ℂ).fieldRange
    (HasForm ℤ ((relationDiagram hd).map u) ↔ entries Y ⊆ (M : Set ℂ)) ∧
    (HasForm ℤ ((outputDiagram hd).map u) ↔ entries Y ⊆ (M : Set ℂ)) := by
  simp only [integral_iff_rational,rational_iff_primeField]
  exact odd_test h ho hc _

theorem odd_degree_test (h : ModelTable hd ((relationDiagram hd).map u) ((outputDiagram hd).map u) Y)
    (ho : Odd d) (hc : (Marked.vectors u Odd).card = (Marked.marks u Odd).card) :
    FieldTest ((relationDiagram hd).map u) ((outputDiagram hd).map u) Y :=
  odd_test h ((odd_points u).mpr ho) hc

end FiniteHilbert.Brackets
