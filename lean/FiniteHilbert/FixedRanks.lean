import FiniteHilbert.StackRanks
import FiniteHilbert.FixedLevels

/-! Rank certificates for the fixed diagrams and the repeating F10 layers. -/

noncomputable section
namespace FiniteHilbert

namespace SmallOrder

variable {n : ℕ} (D : SmallOrder n)

theorem steps (a : Fin n → ℕ) (h : ∀ i j, j ∈ D.children i → a j + 1 = a i) :
    UnitSteps (fun v : D.Vertex ↦ a v.idx) :=
  fun _ _ e ↦ h _ _ ((D.edge_iff _ _).mp e)

theorem ranks {u v : Fin n} (hu : IsBot (D.enum u)) (hv : IsTop (D.enum v))
    (a : Fin n → ℕ) {m : ℕ} (ha : ∀ i j, j ∈ D.children i → a j + 1 = a i)
    (h0 : a u = 0) (hm : a v = m) : Ranks D.Vertex (· = m) :=
  Ranks.unique (D.steps a ha) hu hv h0 hm

end SmallOrder

namespace Fixed

theorem f6_ranks : Ranks f6.Vertex (· = 3) :=
  f6.ranks f6_bottom f6_top ScalarTail.Four.level (by decide) rfl rfl

theorem f7short_ranks : Ranks f7short.Vertex (· = 5) :=
  f7short.ranks f7short_bottom f7short_top Seven.shortLevel (by decide) rfl rfl

theorem f7long_ranks : Ranks f7long.Vertex (· = 5) :=
  f7long.ranks f7long_bottom f7long_top Seven.longLevel (by decide) rfl rfl

theorem f8_1_ranks : Ranks f8_1.Vertex (· = 2) :=
  f8_1.ranks f8_1_bottom f8_1_top Eight.level3 (by decide) rfl rfl

theorem f8_2_ranks : Ranks f8_2.Vertex (· = 4) :=
  f8_2.ranks f8_2_bottom f8_2_top Eight.level4 (by decide) rfl rfl

theorem f8_3_ranks : Ranks f8_3.Vertex (· = 6) :=
  f8_3.ranks f8_3_bottom f8_3_top Eight.level5 (by decide) rfl rfl

theorem f9tail_ranks : Ranks f9tail.Vertex (fun n ↦ n = 5 ∨ n = 6) := by
  refine ⟨_,f9tail.steps f9rank (by decide),?_,?_⟩
  · intro a h
    rw [← h.eq_of_le (f9tail_bottom _)]
    rfl
  intro n
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h : ∀ i, (∀ j, i ∉ f9tail.below j) → f9rank i = 5 ∨ f9rank i = 6 := by decide
    exact h _ ((f9tail.max_iff a).mp ha)
  rintro (rfl | rfl)
  · exact ⟨f9tail.enum 1,(f9tail.max_iff _).mpr (by decide),rfl⟩
  exact ⟨f9tail.enum 0,(f9tail.max_iff _).mpr (by decide),rfl⟩

theorem f12_ranks : Ranks f12.Vertex (· = 6) :=
  f12.ranks f12_bottom f12_top Twelve.level (by decide) rfl rfl

end Fixed

namespace Ternary
open Fixed

def layerLevel : (m : ℕ) → (layers m).V → ℕ
  | 0 => Glue.level lastStep (fun v ↦ ordinaryRank v.idx + 2) (fun v ↦ terminalRank v.idx)
  | m+1 => Glue.level (layers m).first (fun v ↦ ordinaryRank v.idx + (m+3)) (layerLevel m)

theorem layerLevel_first (m : ℕ) (v : body.Vertex) :
    layerLevel m ((layers m).first.send v) = ordinaryRank v.idx + (m+2) := by
  cases m <;> rfl

theorem layerLevel_zero (m : ℕ) : layerLevel m (layers m).bot = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem layer_steps (m : ℕ) : UnitSteps (layerLevel m) := by
  have step (n : ℕ) : UnitSteps (fun v : body.Vertex ↦ ordinaryRank v.idx + n) := by
    have h := body.steps ordinaryRank (by decide)
    intro a b he
    have := h he
    dsimp only at this ⊢
    omega
  induction m with
  | zero =>
    rw [layerLevel]
    apply Glue.unit_steps _ (step _) (terminal.steps terminalRank (by decide))
    have h : ∀ i, terminalRank (lastIndex i) + 1 = ordinaryRank i + 2 := by decide
    exact fun x ↦ h x.idx
  | succ m ih =>
    rw [layerLevel]
    apply Glue.unit_steps _ (step _) ih
    intro x
    rw [layerLevel_first]
    exact Nat.add_assoc _ _ _

theorem layers_ranked (m : ℕ) :
    (layers m).Ranked (fun v ↦ ordinaryRank v.idx + (m+2)) :=
  ⟨layerLevel m,layer_steps m,layerLevel_zero m,layerLevel_first m⟩

theorem layers_ranks (m : ℕ) : Ranks (layers m).V (· = m+6) := by
  apply (layers_ranked m).heights
  change 4 + (m+2) = m+6
  omega

end Ternary
end FiniteHilbert
