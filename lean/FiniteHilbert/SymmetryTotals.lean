import FiniteHilbert.SymmetrySums
import FiniteHilbert.OrderMoments

/-!
# Exact symmetry counts in every length

All sums refer to the actual orders of algebra classes.
-/

noncomputable section
open HilbertModality FiniteHilbert.Inverse
namespace FiniteHilbert.Symmetry

variable {l : ℕ} {H K : HF}

open scoped Classical in
/-- Ordered pairs with at least one order isomorphism. -/
def matching (l : ℕ) := ((Length.functions l) ×ˢ (Length.functions l)).filter
  fun q ↦ Nonempty (Classes q.1 ≃o Classes q.2)

theorem matching_card (l : ℕ) : (matching l).card = pairs l := by
  classical
  rw [matching,Finset.card_filter,Finset.sum_product,pairs]
  simp_rw [sq]
  rw [← sum_by_key l (mult l)]
  refine Finset.sum_congr rfl fun H h ↦ ?_
  change _ = ((Length.functions l).filter (fun K ↦ Length.size K = Length.size H)).card
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun K k ↦ if_congr ((same_key h k).trans eq_comm) rfl rfl

theorem distinct_total (l : ℕ) :
    distinctTotal l = Nat.card (OrderShape.Types l) + correction l 8 := by
  let w := fun m : ℕ ↦ if 0 < m then 1 else 0
  have t := sym_extra l w rfl rfl
  have h (p : ℕ × ℕ) (hp : p ∈ keys l) : w (mult l p) = 1 :=
    if_pos ((mem_keys l p).mp hp)
  have hk : (keys l).card = OrderShape.count l := OrderShape.count_pairs l
  rw [Finset.sum_congr rfl (fun p hp ↦ congrArg (· * 2 ^ bits p) (h p hp)),
    Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul,mul_one,hk] at t
  simp only [one_mul] at t
  rw [OrderShape.count_types]
  exact t

theorem aut_total (l : ℕ) : autTotal l = Length.num l + correction l 9 := by
  rw [sum_aut,← sum_mult]
  exact sym_extra l id rfl rfl

theorem iso_total (l : ℕ) : isoTotal l = (matching l).card + correction l 11 := by
  rw [sum_iso,matching_card]
  exact sym_extra l (· ^ 2) rfl rfl

theorem stable_totals (hl : 13 ≤ l) :
    distinctTotal l = Nat.card (OrderShape.Types l) + 9 ∧
    autTotal l = Length.num l + 10 ∧
    isoTotal l = (matching l).card + 12 := by
  rw [distinct_total,aut_total,iso_total,stable hl,stable hl,stable hl]
  exact ⟨rfl,rfl,rfl⟩

end FiniteHilbert.Symmetry
