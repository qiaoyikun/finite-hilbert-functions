import FiniteHilbert.StableNineDiagram
import FiniteHilbert.NormalRankByMinors
import FiniteHilbert.FixedMinorRanks

/-! Locate the rank-two ideal in the nine-vertex diagram by its cubic minor widths. -/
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
open Four.Probe

theorem width_three_zero (i : Fin 9) : (fixedRanks (Four.sing i)).2 = 0 ↔ 6 ≤ i.val := by
  fin_cases i <;> decide

theorem rank_two_label (i : Fin 9) :
    normalRank (Four.singularPoint i) ≤ 2 ↔ 6 ≤ i.val := by
  rw [← Four.fixed_sing,rank_by_minors (Four.fixed_integral (Four.sing i))]
  exact (congrArg (· = 0) (congrArg Prod.snd (fixed_width (Four.fixed_integral (Four.sing i))))).to_iff.trans
    (width_three_zero i)

theorem rank_label (hn : 4 ≤ n) (i : nine.Vertex) :
    normalRank (nineDiagram hn i).val = if 6 ≤ i.idx.val then 2 else 3 := by
  have ha : normalRank (nineDiagram hn i).val ≤ 3 := (nineDiagram hn i).property
  have hb := rank_min (nineDiagram hn i).val
  have hc : normalRank (nineDiagram hn i).val ≤ 2 ↔ 6 ≤ i.idx.val := by
    rw [nine_apply,normal_adjoin]
    exact rank_two_label i.idx
  split <;> omega

end FiniteHilbert.Segre.Kronecker
