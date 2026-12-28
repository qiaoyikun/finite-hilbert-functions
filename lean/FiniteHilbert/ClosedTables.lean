import FiniteHilbert.MonomialTableZ
import FiniteHilbert.SparseTable
import FiniteHilbert.ClosedDimensions

/-! # Radical products for each closed class, for arbitrary Hilbert functions -/

open HilbertModality
namespace FiniteHilbert.Calculator
open Monomial Monomial.Enumerate

variable {H : HF}

def closedTables (H : HF) : List (StandardWords × SparseTable) :=
  (orderedSets H).map fun D ↦ (standardWords D,(tableZ D).sparse)

theorem closedTables_fst (H : HF) :
    (closedTables H).map Prod.fst = closedList H := by
  rw [closedTables, List.map_map]
  exact orderedSets_map H

theorem mem_closedTables (p : StandardWords × SparseTable) :
    p ∈ closedTables H ↔ ∃ a : Monomial.Closed H,
      p = (standardWords (closedDiagram H a).val, (tableZ (closedDiagram H a).val).sparse) := by
  rw [closedTables,List.mem_map]
  constructor
  · rintro ⟨D,hD,rfl⟩
    let s : ↥(diagrams H) := ⟨D,mem_orderedSets.mp hD⟩
    refine ⟨classify H s,?_⟩
    exact congrArg (fun x : ↥(diagrams H) ↦ (standardWords x.val,(tableZ x.val).sparse))
      ((classify H).symm_apply_apply s).symm
  rintro ⟨a,rfl⟩
  exact ⟨(closedDiagram H a).val,mem_orderedSets.mpr ((classify H).symm a).property,rfl⟩

theorem closedTables_correct (H : HF) :
    (closedTables H).map Prod.fst = closedList H ∧
    (∀ a : Monomial.Closed H, ∃ t, (standardWords (closedDiagram H a).val,t) ∈ closedTables H ∧
      t.Represents a.val) ∧
    ∀ p ∈ closedTables H, ∃! a : Monomial.Closed H, p.2.Represents a.val := by
  refine ⟨closedTables_fst H, fun a ↦ ⟨_, (mem_closedTables _).mpr ⟨a,rfl⟩,
    (closed_tableZ a).sparse⟩, ?_⟩
  intro p hp
  obtain ⟨a,rfl⟩ := (mem_closedTables _).mp hp
  exact ⟨a,(closed_tableZ a).sparse,fun _ hb ↦ Subtype.ext (hb.unique ((closed_tableZ a).sparse))⟩

/-- For the field and full truncations every class is the unique closed class. -/
def singletonTable (H : HF) : IntegralTable := tableZ ((orderedSets H).headD ∅)

theorem singletonTable_correct (h : Nat.card (Classes H) = 1) (a : Classes H) :
    (singletonTable H).Represents a := by
  have hu := (Nat.card_eq_one_iff_unique.mp h).1
  have hc : ClosedOrbit a := (closedOrbit_iff a).mpr fun b _ ↦ (hu.elim a b).le
  let s := (classify H).symm ⟨a,hc⟩
  have hm := mem_orderedSets.mpr s.property
  have hh : (orderedSets H).headD ∅ ∈ orderedSets H := by
    cases he : orderedSets H with
    | nil => exact ((List.ne_nil_of_mem hm) he).elim
    | cons => simp
  let t : ↥(diagrams H) := ⟨_,mem_orderedSets.mp hh⟩
  rw [← hu.elim (classify H t).val a]
  exact classify_tableZ t

end FiniteHilbert.Calculator
