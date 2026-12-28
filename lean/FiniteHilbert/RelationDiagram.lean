import FiniteHilbert.TerminalModality
import FiniteHilbert.QuarticValencies
import FiniteHilbert.QuarticDimensions

/-!
# Binary quartics with one relation

The same parameter, covers and vertex levels work for both complementary
Hilbert functions. The ambient dimensions of the law orbits change.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Terminal FiniteHilbert.Presentation
namespace FiniteHilbert.TerminalQuartic.Relation

abbrev K : HF := [1,2,3,4,4]

theorem pair : Paired H K :=
  paired (n := 2) (d := 4) (q := 1) (r := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def diagram : Vertex ≃o Classes K := TerminalQuartic.diagram.trans pair.orderIso

theorem modality : ModalityExactly K 1 :=
  (pair.exactly_iff 1).mp TerminalQuartic.modality

theorem arrow_iff (v w : Vertex) : Arrow (diagram v) (diagram w) ↔ edge v w :=
  (apply_covBy_apply_iff diagram).trans (cover_iff v w)

theorem closed_iff (a : Classes K) : ClosedOrbit a ↔ a = diagram Vertex.pure := by
  obtain ⟨b,rfl⟩ := pair.dualEquiv.surjective a
  exact (pair.closed_iff b).trans ((TerminalQuartic.closed_iff b).trans
    pair.dualEquiv.injective.eq_iff.symm)

theorem valencies_eq (v : Vertex) :
    valencies (diagram v) = valencies (TerminalQuartic.diagram v) :=
  valencies_congr pair.orderIso _

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = 1 + level v :=
  (pair.fiber_eq _).trans (TerminalQuartic.dimensions v)

theorem law_dimensions (v : Vertex) :
    orbitDimension (diagram v) = 144 + level v ∧ derivations (diagram v) = 25 - level v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have h : radicalDim K = 13 := rfl
  have h' : embDim K = 2 := rfl
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    h,h'] at he
  have hb : level v ≤ 2 := by cases v <;> simp [level]
  omega

theorem unit_steps :
    UnitSteps (fiberDimension (H := K)) ∧ UnitSteps (orbitDimension (H := K)) :=
  dimensions_of_shift diagram
    (fun _ _ h ↦ ((edge_iff _ _).mp ((cover_iff _ _).mp h)).2) 1 dimensions


theorem targets_finite (a : Classes K) : Finite (Targets a) := by
  obtain ⟨b,rfl⟩ := pair.orderIso.surjective a
  have := TerminalQuartic.targets_finite b
  let e : Targets b ≃ Targets (pair.orderIso b) :=
    Equiv.subtypeEquiv pair.orderIso.toEquiv fun _ ↦ (apply_covBy_apply_iff pair.orderIso).symm
  exact Finite.of_equiv _ e

theorem arrow_dimension : Parameters.arrowDimension K = natDim 1 := by
  refine (Parameters.arrow_dichotomy modality).resolve_right fun h ↦ ?_
  apply (Parameters.arrow_two_targets modality.2).mp h
  exact Set.finite_empty.subset fun a ha ↦
    ((not_finite_iff_infinite.mpr ha) (targets_finite a)).elim

end FiniteHilbert.TerminalQuartic.Relation
