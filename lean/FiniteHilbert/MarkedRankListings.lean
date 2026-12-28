import FiniteHilbert.RankNamedBases
import FiniteHilbert.ExactRankQuery

/-! Match the printed names to regular extensions and both kinds of singular vertices. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator Compression RankLabel
variable {n b m : ℕ}

def exactMeaning (n b : ℕ) : Key → Classes [1,n,2] → Prop :=
  if b = n then equalMeaning n b
  else if b = 2 then meaning (exactPrefix n b) 0 0 regularBinary binaryName
  else meaning (exactPrefix n b) 0 1 regularTernary ternaryName

def jointMeaning (n b m : ℕ) : Key → Classes [1,n,2] → Prop :=
  if 3*b-2*m ≤ 1 then scalarMeaning n b m
  else if b = m then equalMeaning n b
  else if 3*b-2*m = 2 then meaning (rankPrefix n b m) 1 0 regularBinary binaryName
  else meaning (rankPrefix n b m) 1 1 regularTernary ternaryName

def rankMeaning (n b : ℕ) : Option ℕ → Key → Classes [1,n,2] → Prop
  | none => exactMeaning n b
  | some m => jointMeaning n b m

theorem exact_named (hb : 2 ≤ b) (hn : b ≤ n) (hf : b ≤ 3) :
    NamedTable (exactRank n b) (rankTable (regularNumber b + if b < n then 1 else 0))
      (exactMeaning n b) := by
  rw [exactMeaning]
  rcases hn.eq_or_lt with rfl|h
  · rw [full_rank_set,if_pos rfl,if_neg (lt_irrefl _),add_zero]
    exact equal_named hb le_rfl hf
  rw [if_neg h.ne,if_pos h]
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl
  · exact RankLabel.named (D := rankThree) (by decide) rfl binaryName threeLabel
      (by decide) binary_top rfl (by decide) (exact_two_diagram h)
  exact RankLabel.named (D := rankSix) (by decide) rfl ternaryName sixLabel
    (by decide) regular_five_top rfl (by decide) (exact_three_diagram h)

theorem joint_named (h : Fits n b m) (ht : 3*b-2*m ≤ 3) :
    NamedTable (rankStratum n b m) (rankTable (rankNumber b m)) (jointMeaning n b m) := by
  rw [jointMeaning]
  by_cases hs : 3*b-2*m ≤ 1
  · rw [if_pos hs]
    exact h.scalar_named hs
  rw [if_neg hs]
  rcases h.2.1.eq_or_lt with rfl|hm
  · rw [if_pos rfl,show rankNumber b b = regularNumber b by
      simp [rankNumber,show 3*b-2*b = b by omega]]
    exact equal_named h.1 h.2.2.1 (by omega)
  rw [if_neg hm.ne]
  rcases (show 3*b-2*m = 2 ∨ 3*b-2*m = 3 by omega) with he|he
  · rw [if_pos he,rankNumber,he,if_pos hm,if_pos ⟨hm,le_rfl⟩]
    exact RankLabel.named (D := rankFour) (by decide) rfl binaryName fourLabel
      (by decide) binary_top rfl (by decide) (h.four_diagram hm he)
  rw [if_neg (show 3*b-2*m ≠ 2 by omega),rankNumber,he,if_pos hm,if_pos ⟨hm,by decide⟩]
  exact RankLabel.named (D := rankSeven) (by decide) rfl ternaryName sevenLabel
    (by decide) regular_five_top rfl (by decide) (h.seven_diagram hm he)

end FiniteHilbert.Segre.Kronecker
