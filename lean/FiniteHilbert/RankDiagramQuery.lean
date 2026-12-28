import FiniteHilbert.RankTableAvailability
import FiniteHilbert.ExactRankListing
import FiniteHilbert.JointRankListing
import FiniteHilbert.RankTableCorrectness
import FiniteHilbert.ExactRankQuery

/-! Certify the normal-rank query on the class space, with or without an active dimension. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {n b : ℕ} {a : Option ℕ} {g : Table}

theorem rankFamily_arrow (x y : rankFamily n b a) : Arrow x.val y.val ↔ Arrow x y := by
  cases a with
  | none => exact exact_arrow x y
  | some _ => exact stratum_arrow x y

theorem rankQuery_graph_cases (hg : (rankQuery n b a).graph = some g) :
    (a = none ∧ 2 ≤ b ∧ b ≤ n ∧ b ≤ 3 ∧
      g = rankTable (regularNumber b + if b < n then 1 else 0)) ∨
    (∃ m, a = some m ∧ Fits n b m ∧ 3*b-2*m ≤ 3 ∧ g = rankTable (rankNumber b m)) ∨
    (rankFamily n b a = ∅ ∧ g = []) := by
  cases a with
  | none =>
    by_cases h : 2 ≤ b ∧ b ≤ n
    · rw [rankQuery,if_pos h,rankReport] at hg
      split at hg
      · rename_i hf
        exact .inl ⟨rfl,h.1,h.2,hf,(Option.some.inj hg).symm⟩
      cases hg
    rw [rankQuery,if_neg h] at hg
    exact .inr (.inr ⟨Set.not_nonempty_iff_eq_empty.mp (mt exact_nonempty.mp h),
      (Option.some.inj hg).symm⟩)
  | some m =>
    by_cases h : Fits n b m
    · rw [rankQuery,if_pos h,rankReport] at hg
      split at hg
      · rename_i hf
        exact .inr (.inl ⟨m,rfl,h,hf,(Option.some.inj hg).symm⟩)
      cases hg
    rw [rankQuery,if_neg h] at hg
    exact .inr (.inr ⟨Set.not_nonempty_iff_eq_empty.mp (mt rank_nonempty.mp h),
      (Option.some.inj hg).symm⟩)

theorem rankQuery_listed (hg : (rankQuery n b a).graph = some g) :
    Listed (↥(rankFamily n b a)) g := by
  rcases rankQuery_graph_cases hg with ⟨rfl,hb,hn,hf,rfl⟩ | ⟨m,rfl,h,hf,rfl⟩ | ⟨he,rfl⟩
  · exact exact_listed hb hn hf
  · exact joint_listed h hf
  rw [he]
  exact empty_listed

theorem rankQuery_graph_iff (n b : ℕ) (a : Option ℕ) :
    (rankQuery n b a).graph.isSome ↔ (rankFamily n b a).Finite :=
  RankReport.graph_iff (rankQuery_spec n b a)

theorem rankQuery_correct (hg : (rankQuery n b a).graph = some g) :
    TableCorrect (rankFamily n b a) g :=
  (rankQuery_listed hg).correct rankFamily_arrow

end FiniteHilbert.Segre.Kronecker
