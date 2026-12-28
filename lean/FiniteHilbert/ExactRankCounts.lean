import FiniteHilbert.RankIdealDimension
import FiniteHilbert.FiniteRankCounts
import FiniteHilbert.StableThreeDiagram

/-! Count all classes at fixed normal rank and give the infinite alternative. -/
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
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants
variable {b a z : ℕ}

theorem exact_finite (hb : 2 ≤ b) (hn : b ≤ n) : (exactRank n b).Finite ↔ b ≤ 3 := by
  rw [finite_of_spectrum (exact_constructible n b) (fun k ↦ exact_spectrum k hb hn)]
  omega

theorem exact_continuum (hb : 4 ≤ b) (hn : b ≤ n) : Nonempty (↥(exactRank n b) ≃ ℂ) :=
  (exact_constructible n b).continuum fun hf ↦ (show 3 < b from hb).not_ge
    ((exact_finite (by omega) hn).mp hf)

theorem exact_two (hn : 3 ≤ n) : (exactRank n 2).ncard = 3 := by
  have he : exactRank n 2 = rankIdeal n 2 :=
    Set.ext fun x ↦ ⟨fun h ↦ le_of_eq h,fun h ↦ le_antisymm h (rank_min x)⟩
  rw [he,← Set.Nat.card_coe_set_eq]
  exact (three_counts hn).1

theorem exact_three (hn : 4 ≤ n) : (exactRank n 3).ncard = 6 := by
  have he : exactRank n 3 = rankIdeal n 3 \ rankIdeal n 2 := by
    ext x
    change normalRank x = 3 ↔ normalRank x ≤ 3 ∧ ¬normalRank x ≤ 2
    omega
  have hi : rankIdeal n 2 ⊆ rankIdeal n 3 := fun _ hx ↦ le_trans hx (by decide : (2:ℕ) ≤ 3)
  have hf : (rankIdeal n 2).Finite := ideal_finite.mpr (by omega)
  rw [he,Set.ncard_diff hi hf,← Set.Nat.card_coe_set_eq,← Set.Nat.card_coe_set_eq,
    (three_counts (n := n) (by omega)).1,(nine_counts hn).1]

theorem exact_card (hb : 2 ≤ b) (hn : b ≤ n) (hf : b ≤ 3) :
    (exactRank n b).ncard = regularNumber b + if b < n then 1 else 0 := by
  rcases hn.eq_or_lt with rfl | hl
  · have he : exactRank b b = rankStratum b b b := by
      ext x
      change normalRank x = b ↔ normalRank x = b ∧ activeDim x = b
      have := active_le x
      have := normal_active x
      omega
    rw [he,rank_card (by unfold Fits; omega) (by omega)]
    simp [rankNumber,show 3*b-2*b = b by omega]
  rw [if_pos hl]
  rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
  · exact exact_two hl
  exact exact_three hl

end FiniteHilbert.Segre.Kronecker
