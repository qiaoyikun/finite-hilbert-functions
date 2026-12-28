import FiniteHilbert.StableRankIdeal

/-! Identify the nine-class rank ideal in every size from four onward. -/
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

def stableSingular (hm : b + 1 ≤ m) (hb : 3*b/2 ≤ b+1) :
    SingularPencil.locus (b+1) ≃o rankIdeal m b :=
  (OrderIso.setCongr _ _ (rank_singular b).symm).trans (rankIso (by omega) hm hb)

def nineDiagram (hn : 4 ≤ n) : nine.Vertex ≃o rankIdeal n 3 :=
  diagram.trans (stableSingular hn (by decide))

theorem nine_apply (hn : 4 ≤ n) (i : nine.Vertex) :
    (nineDiagram hn i).val = adjoin (by decide) (by decide) hn (diagram i).val := rfl

theorem nine_arrow (hn : 4 ≤ n) (i j : nine.Vertex) :
    Arrow (nineDiagram hn i).val (nineDiagram hn j).val ↔ j.idx ∈ nine.children i.idx := by
  rw [nine_apply,nine_apply,adjoin_arrow]
  exact SingularPencil.FourVariables.arrow_iff i j

theorem nine_counts (hn : 4 ≤ n) :
    Nat.card (rankIdeal n 3) = 9 ∧ coverCount (rankIdeal n 3) = 10 := by
  let e := stableSingular (b := 3) hn (by decide)
  rw [← Nat.card_congr e.toEquiv,← coverCount_congr e]
  exact ⟨SingularPencil.FourVariables.counts.1,SingularPencil.FourVariables.counts.2.1⟩

end FiniteHilbert.Segre.Kronecker
