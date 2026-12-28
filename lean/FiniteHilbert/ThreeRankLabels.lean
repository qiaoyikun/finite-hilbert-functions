import FiniteHilbert.NineRankLabels

/-! Read the three smallest ranks on the existing ternary diagram. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
open SingularPencil.FourVariables
open Pencils

theorem ternary_rank_two (i : Fin 8) :
    normalRank (outputDiagram (Fixed.pencils.enum i)) ≤ 2 ↔ 5 ≤ i.val := by
  have he : Four.singularPoint i.succ = old i := by
    change label i.succ = old i
    rw [label,Fin.cons_succ]
  have hh := rank_two_label i.succ
  rw [he,old,extend,normal_adjoin,Fin.val_succ] at hh
  exact hh.trans (by omega)

def three : SmallOrder 3 where
  name := !["O7","O6","O8"]
  below := ![[2],[2],[]]
  children := ![[2],[2],[]]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

def slot (i : Fin 3) : Fin 8 := ⟨i.val+5,by omega⟩

theorem slot_le (i j : Fin 3) :
    outputDiagram (Fixed.pencils.enum (slot i)) ≤ outputDiagram (Fixed.pencils.enum (slot j)) ↔
      three.enum i ≤ three.enum j := by
  rw [OrderIso.le_iff_le]
  change slot i = slot j ∨ slot i ∈ Fixed.pencils.below (slot j) ↔
    i = j ∨ i ∈ three.below j
  revert i j
  decide

def threeEmbedding : three.Vertex ↪o Classes [1,3,2] :=
  OrderEmbedding.ofMapLEIff (fun x ↦ outputDiagram (Fixed.pencils.enum (slot x.idx)))
    (fun x y ↦ slot_le x.idx y.idx)

theorem three_range : Set.range threeEmbedding = rankIdeal 3 2 := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (ternary_rank_two (slot i.idx)).mpr (by simp [slot])
  intro h
  obtain ⟨⟨i⟩,rfl⟩ := outputDiagram.surjective x
  have hi := (ternary_rank_two i).mp h
  let j : Fin 3 := ⟨i.val-5,by omega⟩
  have he : slot j = i := Fin.ext (Nat.sub_add_cancel hi)
  exact ⟨three.enum j,congrArg (fun a ↦ outputDiagram (Fixed.pencils.enum a)) he⟩

end FiniteHilbert.Segre.Kronecker
