import FiniteHilbert.QuaternaryPanel
import FiniteHilbert.QuarticCalculator

/-! Rational labels and all their outgoing comparisons, in either algebra order. -/
open HilbertModality FiniteHilbert.Calculator
namespace FiniteHilbert.Segre.Four

abbrev RationalParameter := {t : Option ℚ // t ≠ some (-27/64)}

inductive Label
  | core (i : Fin 21)
  | moving (t : RationalParameter)
  deriving DecidableEq

namespace Label

noncomputable def parameter (t : RationalParameter) : Parameter :=
  ⟨t.val.map Rat.cast,fun h ↦ t.property ((TerminalQuartic.Label.cast_special _).mp h)⟩

noncomputable def vertex : Label → Vertex
  | .core i => .core i
  | .moving t => .moving (parameter t)

theorem injective : Function.Injective vertex := by
  rintro (i|s) (j|t) he
  · exact congrArg Label.core (Vertex.core.inj he)
  · contradiction
  · contradiction
  apply congrArg Label.moving
  apply Subtype.ext
  apply TerminalQuartic.Label.regular.inj
  apply TerminalQuartic.Label.injective
  exact congrArg TerminalQuartic.Vertex.regular (congrArg Subtype.val (Vertex.moving.inj he))

def presentation : Label → ℕ
  | .core i => fixedDim i
  | .moving _ => 15

def dims (H : HF) (l : Label) := dimensionData H l.presentation

def targets : Label → List Label
  | .core i => (coreOrder.children i).map Label.core
  | .moving _ => [.core 1]

def below : Label → List Label
  | .core i => (coreOrder.below i).map Label.core
  | .moving _ => (1 :: coreOrder.below 1).map Label.core

theorem distinct_targets (l : Label) : l.targets.Nodup ∧ l.below.Nodup := by
  have hi : Function.Injective Label.core := fun _ _ ↦ Label.core.inj
  cases l with
  | core i =>
    exact ⟨(coreOrder.distinct i).map hi,((by decide : ∀ j, (coreOrder.below j).Nodup) i).map hi⟩
  | moving _ => exact ⟨by simp [targets],(by decide : (1 :: coreOrder.below 1).Nodup).map hi⟩

variable {H : HF} (l : Label) (P : Panel H)

theorem dims_correct : l.dims H = dimensionsOf (P.labels l.vertex) := by
  apply dimensionData_spec
  rw [P.dim]
  cases l <;> rfl

theorem targets_correct (a : Classes H) :
    Arrow (P.labels l.vertex) a ↔ ∃ b ∈ l.targets, a = P.labels b.vertex := by
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  rw [Arrow,apply_covBy_apply_iff,vertex_covers]
  cases l <;> cases v <;> simp [vertex,Edge,targets]

theorem below_correct (a : Classes H) :
    a < P.labels l.vertex ↔ ∃ b ∈ l.below, a = P.labels b.vertex := by
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  rw [P.labels.lt_iff_lt,lt_iff_le_and_ne]
  change Below v l.vertex ∧ _ ↔ _
  cases l with
  | core i =>
    cases v with
    | core j =>
      have hn (h : j ∈ coreOrder.below i) : j ≠ i := (coreOrder.sorted _ _ h).ne.symm
      simp [vertex,Below,Under,below]
      tauto
    | moving t => simp [vertex,Below,below]
  | moving s =>
    cases v with
    | core j => simp [vertex,Below,Under,below]
    | moving t => simp [vertex,Below,below]

end Label

end FiniteHilbert.Segre.Four
