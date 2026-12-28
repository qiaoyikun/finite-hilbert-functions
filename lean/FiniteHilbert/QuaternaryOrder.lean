import FiniteHilbert.PencilFixedOrder

/-! The full Hasse diagrams of (1,4,2) and (1,4,8), on dual classes. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

inductive Vertex where
  | core (i : Fin 21)
  | moving (s : Parameter)

open Vertex

def value : Vertex → Classes [1,4,2]
  | Vertex.core i => fixed i
  | moving s => generic s

theorem value_bijective : Function.Bijective value := by
  constructor
  · rintro (i|s) (j|t) h
    · exact congrArg Vertex.core (fixed_inj h)
    · exact (generic_ne_core t i h.symm).elim
    · exact (generic_ne_core s j h).elim
    exact congrArg moving (generic_injective h)
  intro a
  rcases core_full a with ⟨i,rfl⟩|⟨t,rfl⟩
  · exact ⟨Vertex.core i,rfl⟩
  exact ⟨moving t,rfl⟩

def Below : Vertex → Vertex → Prop
  | Vertex.core i, Vertex.core j => Under i j
  | Vertex.core i, moving _ => Under i 1
  | moving _, Vertex.core _ => False
  | moving s, moving t => s = t

theorem compare (u v : Vertex) : value u ≤ value v ↔ Below u v := by
  cases u with
  | core i =>
    cases v with
    | core j => exact fixed_iff i j
    | moving _ => exact fixed_le_generic
  | moving s =>
    cases v with
    | core j => exact iff_false_intro (not_generic_le_fixed s j)
    | moving t => exact ⟨generic_le,fun h ↦ (congrArg generic h).le⟩

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := (compare _ _).mp le_rfl
  le_trans _ _ _ h k := (compare _ _).mp (((compare _ _).mpr h).trans ((compare _ _).mpr k))
  le_antisymm _ _ h k := value_bijective.1
    (le_antisymm ((compare _ _).mpr h) ((compare _ _).mpr k))

def diagram : Vertex ≃o Classes [1,4,2] where
  toEquiv := Equiv.ofBijective value value_bijective
  map_rel_iff' := compare _ _

def dualDiagram : Vertex ≃o Classes [1,4,8] :=
  diagram.trans SingularPencil.FourVariables.polar

theorem dual_pair (u : Vertex) : SymSq.DualPair (diagram u) (dualDiagram u) :=
  SingularPencil.FourVariables.polar_pair _

def Edge : Vertex → Vertex → Prop
  | Vertex.core i, Vertex.core j => j ∈ coreOrder.children i
  | moving _, Vertex.core j => j = 1
  | _, moving _ => False

theorem covers (u v : Vertex) : Arrow (diagram u) (diagram v) ↔ Edge u v := by
  cases u with
  | core i =>
    cases v with
    | core j => exact fixed_arrow i j
    | moving t =>
      change Arrow (fixed i) (generic t) ↔ False
      exact iff_false_intro (fun h ↦ not_generic_le_fixed t i h.le)
  | moving t =>
    cases v with
    | core j =>
      change Arrow (generic t) (fixed j) ↔ j = 1
      rw [generic_arrow]
      change fixed j = fixed 1 ↔ j = 1
      exact fixed_inj.eq_iff
    | moving s =>
      change Arrow (generic t) (generic s) ↔ False
      rw [generic_arrow]
      exact iff_false_intro (generic_ne s 1)

theorem vertex_covers (u v : Vertex) : v ⋖ u ↔ Edge u v :=
  (apply_covBy_apply_iff diagram).symm.trans (covers u v)

theorem dual_covers (u v : Vertex) : Arrow (dualDiagram u) (dualDiagram v) ↔ Edge u v :=
  (apply_covBy_apply_iff dualDiagram).trans (vertex_covers u v)

end FiniteHilbert.Segre.Four
