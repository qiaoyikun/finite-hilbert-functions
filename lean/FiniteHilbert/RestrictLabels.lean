import FiniteHilbert.LabelledDiagram

/-!
# Comparing vertices in different labelled parts

A single match induces a match on each part. Comparisons between
different parts still refer to the ambient order and its covers.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Diagrams

variable {J : Type} {H : HF} {S T : J → Set (Classes H)}

def includePart (i : J) (x : S i) : ↑(⋃ j, S j) :=
  ⟨x.val,Set.mem_iUnion.mpr ⟨i,x.property⟩⟩

def Labelled.part (e : Labelled S T) (i : J) : Matches (S i) (T i) where
  iso := {
    toFun := fun x ↦ ⟨(e.iso (includePart i x)).val,(e.label _ i).mpr x.property⟩
    invFun := fun x ↦ ⟨(e.iso.symm (includePart i x)).val,(e.symm.label _ i).mpr x.property⟩
    left_inv := fun x ↦ Subtype.ext (congrArg (fun z : ↑(⋃ j, S j) ↦ z.val)
      (e.iso.symm_apply_apply (includePart i x)))
    right_inv := fun x ↦ Subtype.ext (congrArg (fun z : ↑(⋃ j, T j) ↦ z.val)
      (e.iso.apply_symm_apply (includePart i x)))
    map_rel_iff' := fun {x y} ↦ e.iso.le_iff_le (x := includePart i x) (y := includePart i y)
  }
  dimension x := e.dimension (includePart i x)
  valency x := e.valency (includePart i x)
  ambient x y := e.ambient (includePart i x) (includePart i y)

theorem Labelled.cross (e : Labelled S T) {i j : J} (x : S i) (y : S j) :
    (((e.part i).iso x).val ≤ ((e.part j).iso y).val ↔ x.val ≤ y.val) ∧
    (Arrow ((e.part i).iso x).val ((e.part j).iso y).val ↔ Arrow x.val y.val) :=
  ⟨e.iso.le_iff_le (x := includePart i x) (y := includePart j y),
    e.ambient (includePart i x) (includePart j y)⟩

theorem Labelled.target (e : Labelled S T) {i j : J} (x : S i) {c : Classes H}
    (hs : c ∈ S j) (ht : T j = {c}) :
    (c ≤ ((e.part i).iso x).val ↔ c ≤ x.val) ∧
    (Arrow ((e.part i).iso x).val c ↔ Arrow x.val c) := by
  have h : ((e.part j).iso ⟨c,hs⟩).val = c :=
    e.fixed hs ht (includePart j ⟨c,hs⟩) rfl
  have a := (e.cross (j := i) (i := j) ⟨c,hs⟩ x).1
  have b := (e.cross (j := j) x ⟨c,hs⟩).2
  rw [h] at a b
  exact ⟨a,b⟩

end FiniteHilbert.Diagrams
