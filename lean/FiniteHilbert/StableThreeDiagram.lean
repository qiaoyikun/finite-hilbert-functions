import FiniteHilbert.ThreeRankLabels

/-! Transport the two rank-two arrows to every size from three onward. -/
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

def threeDiagram (hn : 3 ≤ n) : three.Vertex ≃o rankIdeal n 2 :=
  ((OrderEmbedding.orderIso (f := threeEmbedding)).trans
    (OrderIso.setCongr _ _ three_range)).trans (rankIso (by decide) hn (by decide))

theorem three_apply (hn : 3 ≤ n) (i : three.Vertex) :
    (threeDiagram hn i).val = adjoin (by decide) (by decide) hn
      (outputDiagram (Fixed.pencils.enum (slot i.idx))) := rfl

theorem slot_arrow (i j : Fin 3) : slot j ∈ Fixed.pencils.children (slot i) ↔
    j ∈ three.children i := by
  revert i j
  decide

theorem three_arrow (hn : 3 ≤ n) (i j : three.Vertex) :
    Arrow (threeDiagram hn i).val (threeDiagram hn j).val ↔
      j.idx ∈ three.children i.idx := by
  rw [three_apply,three_apply,adjoin_arrow]
  exact outputDiagram.map_covBy.trans ((Fixed.pencils.edge_iff _ _).trans
    (slot_arrow i.idx j.idx))

theorem three_counts (hn : 3 ≤ n) :
    Nat.card (rankIdeal n 2) = 3 ∧ coverCount (rankIdeal n 2) = 2 := by
  rw [← Nat.card_congr (threeDiagram hn).toEquiv,← coverCount_congr (threeDiagram hn),
    three.vertices,three.covers]
  decide

end FiniteHilbert.Segre.Kronecker
