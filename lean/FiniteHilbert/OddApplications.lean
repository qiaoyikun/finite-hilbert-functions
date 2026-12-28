import FiniteHilbert.OddFieldTest
import FiniteHilbert.OddMarkOrbit
import FiniteHilbert.SimpleGalois
import FiniteHilbert.MarkingMinimum

/-! On independent support the unmarked models can lie strictly below every
marking, even over the field of moduli itself. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {d : ℕ} {u : Vec d} {k L : Subfield ℂ} {hd : 2 ≤ d}
  {σ : ℂ ≃+* ℂ} {B : Finset (Vec (d+1))} {P : ℕ → Prop}

open Moments

theorem small_or_odd (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hu : IndependentSupport k u) (ho : Odd (Marked.marks u P).card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  by_cases h : 5 ≤ distinct u
  · exact odd_descent hL ho (hu.mark_count h P)
  obtain ⟨i,hi⟩ := (markingDegree_one hL).mp (four_mark hL (by omega))
  exact Marked.models hd u i L hi

theorem independent_odd (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hu : IndependentSupport k u) (ho : Odd d) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  small_or_odd hL hu ((odd_points u).mpr ho)

theorem simple_odd (hd : 2 ≤ d) (hs : 5 ≤ d) (ho : Odd d) (hu : AlgebraicIndependent k u) :
    let M := moduliField k ((relationDiagram hd).map u)
    HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) ∧
      ¬ HasMark M u ∧ markingDegree M u = d ∧
      ∀ t, Separates u t →
        (∀ i, (minpoly M (sample u t i)).natDegree = d) ∧
          Module.finrank M (markField M u t (fun _ ↦ True)) = d.factorial := by
  let M := moduliField k ((relationDiagram hd).map u)
  have hL : moduliField k ((relationDiagram hd).map u) ≤ M := le_rfl
  have hK : M ≤ coefficientField k u := moduli_le_coefficients hd k u
  obtain ⟨hr,hc⟩ := independent_odd hL hu.coe_range ho
  have he : markingDegree M u = d := (simple_cost hu hs hL hK).csInf_eq
  refine ⟨hr,hc,mt (markingDegree_one hL).mpr (by omega),he,fun t ht ↦ ?_⟩
  exact ⟨simple_degree hu hs hL hK ht,simple_splitting_degree ht hs hu hL hK⟩

end FiniteHilbert.Brackets
