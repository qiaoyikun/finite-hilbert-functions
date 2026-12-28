import FiniteHilbert.SmallRegularCounts
import FiniteHilbert.ThreeRankLabels

/-! Read the two regular diagrams from the binary and ternary class orders. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision Deformation
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

def regularBinary : Fin 2 ≃o RegularClasses 2 := by
  have he : (SingularPencil.locus 2)ᶜ = Set.univ :=
    Set.eq_univ_of_forall fun _ h ↦ (by have := singular_min h; omega)
  exact ((Binary.Short.diagram (a := 2) (by decide)).trans
    OrderIso.Set.univ.symm).trans (OrderIso.setCongr _ _ he.symm)

def regularFive : SmallOrder 5 where
  name := !["O1","O2","O3","O4","O5"]
  below := ![[1,2,3,4],[2,3,4],[4],[4],[]]
  children := ![[1],[2,3],[4],[4],[]]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def regularSlot (i : Fin 5) : Fin 8 := ⟨i.val,by omega⟩

theorem regular_slot_le (i j : Fin 5) :
    Pencils.outputDiagram (Fixed.pencils.enum (regularSlot i)) ≤
    Pencils.outputDiagram (Fixed.pencils.enum (regularSlot j)) ↔
    regularFive.enum i ≤ regularFive.enum j := by
  rw [OrderIso.le_iff_le]
  change regularSlot i = regularSlot j ∨ regularSlot i ∈ Fixed.pencils.below (regularSlot j) ↔
    i = j ∨ i ∈ regularFive.below j
  revert i j
  decide

def regularEmbedding : regularFive.Vertex ↪o Classes [1,3,2] :=
  OrderEmbedding.ofMapLEIff (fun x ↦ Pencils.outputDiagram
    (Fixed.pencils.enum (regularSlot x.idx))) (fun x y ↦ regular_slot_le x.idx y.idx)

theorem regular_range : Set.range regularEmbedding = (SingularPencil.locus 3)ᶜ := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩ h
    have hl := (ternary_rank_two (regularSlot i.idx)).mp (Nat.le_of_lt_succ (singular_iff_rank.mp h))
    exact i.idx.isLt.not_ge hl
  intro hx
  obtain ⟨⟨i⟩,rfl⟩ := Pencils.outputDiagram.surjective x
  have hi : i.val < 5 := lt_of_not_ge fun h ↦ hx (singular_iff_rank.mpr
    (Nat.lt_succ_of_le ((ternary_rank_two i).mpr h)))
  exact ⟨regularFive.enum ⟨i.val,hi⟩,rfl⟩

def regularTernary : regularFive.Vertex ≃o RegularClasses 3 :=
  (OrderEmbedding.orderIso (f := regularEmbedding)).trans (OrderIso.setCongr _ _ regular_range)

end FiniteHilbert.Segre.Kronecker
