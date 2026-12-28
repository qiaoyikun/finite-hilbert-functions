import FiniteHilbert.Rows

open HilbertModality
namespace FiniteHilbert.Calculator

/-!
# Enumerating a finite order with certified labels and adjacency lists

A label consists of a layer number and either a numerical or a text label
within the layer. Layer zero is the first layer. This keeps the indices
independent of how a diagram is typeset.
-/

abbrev Tag := ℕ ⊕ String
abbrev Key := ℕ × Tag
abbrev Table := List (Key × List Key)

structure Listing (P : Type) [PartialOrder P] where
  vertices : List P
  distinct : vertices.Nodup
  complete : ∀ x, x ∈ vertices
  name : P → Key
  unique : Function.Injective name
  children : P → List P
  nodup : ∀ x, (children x).Nodup
  spec : ∀ x y, y ∈ children x ↔ Arrow x y

namespace Listing

variable {n : ℕ} {P Q : Type} [PartialOrder P] [PartialOrder Q]

def table (D : Listing P) : Table :=
  D.vertices.map fun x ↦ (D.name x, (D.children x).map D.name)

/-- The vertices run from the general to the special end of a chain. -/
def chain (label : Fin n → Tag) (h : Function.Injective label) : Listing (Fin n) where
  vertices := (List.finRange n).reverse
  distinct := List.nodup_reverse.mpr (List.nodup_finRange n)
  complete x := List.mem_reverse.mpr (List.mem_finRange _)
  name i := (0,label i)
  unique _ _ he := h (congrArg Prod.snd he)
  children x := if h : 0 < x.val then [⟨x.val-1,by omega⟩] else []
  nodup x := by split <;> simp
  spec x y := by
    rw [Arrow,chain_cov]
    split
    · simp only [List.mem_singleton,Fin.ext_iff]; omega
    simp only [List.not_mem_nil,false_iff]; omega

def small (D : SmallOrder n) (hinj : ∀ i j, D.name i = D.name j → i = j) :
    Listing D.Vertex where
  vertices := (List.finRange n).map D.enum
  distinct := (List.nodup_finRange _).map D.enum.injective
  complete x := List.mem_map.mpr ⟨x.idx,List.mem_finRange _,rfl⟩
  name i := (0,.inr (D.name i.idx))
  unique := by
    rintro ⟨i⟩ ⟨j⟩ h
    exact congrArg D.enum (hinj i j (Sum.inr.inj (congrArg Prod.snd h)))
  children x := (D.children x.idx).map D.enum
  nodup x := (D.distinct _).map D.enum.injective
  spec x y := by
    rw [Arrow,D.edge_iff]
    exact List.mem_map_of_injective D.enum.injective (a := y.idx)

def next (k : Key) : Key := (k.1+1,k.2)

theorem next_inj : Function.Injective next := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  simpa [next] using h

private theorem upper_inj (f : Link P Q) : Function.Injective (Glue.upper (f := f)) :=
  fun _ _ ↦ Glue.upper.inj

private theorem lower_inj (f : Link P Q) : Function.Injective (Glue.lower (f := f)) :=
  fun _ _ ↦ Glue.lower.inj

open Glue in
/-- Attach one layer with one additional downward edge per vertex. -/
def prepend (f : Link P Q) (A : Listing P) (B : Listing Q)
    (h : ∀ x, (A.name x).1 = 0) : Listing (Glue f) where
  vertices := A.vertices.map upper ++ B.vertices.map lower
  distinct := by
    refine List.nodup_append.mpr ⟨A.distinct.map (upper_inj f),B.distinct.map (lower_inj f),?_⟩
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp
  complete x := by
    cases x with
    | upper x => exact List.mem_append_left _ (List.mem_map_of_mem (A.complete x))
    | lower x => exact List.mem_append_right _ (List.mem_map_of_mem (B.complete x))
  name
    | upper x => A.name x
    | lower y => next (B.name y)
  unique := by
    rintro (x|x) (y|y) he
    · exact congrArg upper (A.unique he)
    · have := congrArg Prod.fst he
      simp [next,h] at this
    · have := congrArg Prod.fst he
      simp [next,h] at this
    · exact congrArg lower (B.unique (next_inj he))
  children
    | upper x => lower (f.send x) :: (A.children x).map upper
    | lower y => (B.children y).map lower
  nodup := by
    rintro (x|x)
    · exact List.nodup_cons.mpr ⟨by simp,(A.nodup x).map (upper_inj f)⟩
    exact (B.nodup x).map (lower_inj f)
  spec := by
    rintro (x|x) (y|y)
    · simpa [Arrow,upper_cov] using A.spec x y
    · simp [Arrow,cross_cov]
    · have hn : ¬ (upper y : Glue f) ⋖ lower x := fun hh ↦ not_back hh.le
      simp [Arrow,hn]
    · simpa [Arrow,lower_cov] using B.spec x y

end Listing

end FiniteHilbert.Calculator
