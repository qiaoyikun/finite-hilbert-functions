import FiniteHilbert.EightVariation
import FiniteHilbert.EightDiagram
import FiniteHilbert.ScalarDimensions

/-! Presentation and law dimensions at all eighteen vertices in F8. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight
open Presentation Fixed

variable {s : ℕ}

theorem ListAt.dimensions (P : ListAt s) (r : Fin (3*s+3) → ℕ) {a b : Fin (3*s+3)}
    (ha : IsBot (P.poset.enum a)) (hb : IsTop (P.poset.enum b))
    (hr : ∀ i j, j ∈ P.poset.children i → r j + 1 = r i)
    (hra : r a = 0) (hrb : r b = 2*(s+1))
    (hz : ∀ B : FrameAt s, W B (rep (P.idx a)) 0 3 = 0) (v : P.poset.Vertex) :
    fiberDimension (P.diagram v) = s+1+r v.idx := by
  let B := (basis s).some
  have hp (i : Fin (3*s+3)) :
      fiberDimension (P.diagram (P.poset.enum i)) =
        finrank ℂ (LinearMap.range (words B (rep (P.idx i))).test) :=
    (words B _).fiber_rank (H := F s) rfl (P.mem_table B i)
  have hi := (fiberDimension_strictMono _).comp P.diagram.strictMono
  have hl : s+1+r a ≤ fiberDimension (P.diagram (P.poset.enum a)) := by
    rw [hp,hra,add_zero]
    exact rank_lower B _ (hz B)
  have hu : fiberDimension (P.diagram (P.poset.enum b)) ≤ s+1+r b := by
    rw [hp,hrb]
    apply (rank_upper B _).trans
    rw [(mem B P.cutoff _).2.2.2.2 2 (by rw [degree]; omega)]
    simp [F,Binary.Eight.F,block,List.sum_replicate]
    omega
  exact congrFun ((P.poset.steps r hr).squeeze hi ha hb (k := s+1) hl hu) v

theorem dim_three (v : f8_1.Vertex) :
    fiberDimension (three.diagram v) = 1+level3 v.idx := by
  refine three.dimensions level3 f8_1_bottom f8_1_top (by decide) rfl rfl ?_ v
  intro B
  change W B (row 0 0 1 0 0 0) 0 (0+3) = 0
  rw [high]
  simp [row,stop B _ (show 0+3 < 0+4+0 by decide)]

theorem dim_four (v : f8_2.Vertex) :
    fiberDimension (four.diagram v) = 2+level4 v.idx := by
  refine four.dimensions level4 f8_2_bottom f8_2_top (by decide) rfl rfl ?_ v
  intro B
  change W B (row 0 0 0 0 1 0) 0 (0+3) = 0
  rw [high]
  simp [row,stop B _ (show 1+3 < 0+5+0 by decide)]

theorem dim_five (v : f8_3.Vertex) :
    fiberDimension (five.diagram v) = 3+level5 v.idx := by
  refine five.dimensions level5 f8_3_bottom f8_3_top (by decide) rfl rfl ?_ v
  intro B
  change W B (row 0 0 0 0 0 0) 0 (0+3) = 0
  rw [high]
  simp [row]

theorem unit (s : ℕ) (hs : s ≤ 2) :
    UnitSteps (fiberDimension (H := F s)) ∧ UnitSteps (orbitDimension (H := F s)) := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl|rfl|rfl
  · exact dimensions_of_shift three.diagram (f8_1.steps level3 (by decide)) 1 dim_three
  · exact dimensions_of_shift four.diagram (f8_2.steps level4 (by decide)) 2 dim_four
  exact dimensions_of_shift five.diagram (f8_3.steps level5 (by decide)) 3 dim_five

end FiniteHilbert.Eight
