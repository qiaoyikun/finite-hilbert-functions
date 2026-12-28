import FiniteHilbert.OrderRecovery

/-!
# Counting ordered pairs with the same degeneration order

If a key occurs m times, it contributes m² ordered pairs. For m in
{1,2} this is 3m − 2. The only other terms arise from the one-point
order and the three-point chain at lengths seven and nine.
-/

noncomputable section
open HilbertModality FiniteHilbert.Inverse
namespace FiniteHilbert.Symmetry

variable {l : ℕ} {H K : HF}

def pairs (l : ℕ) := ∑ p ∈ keys l, mult l p ^ 2

def residual (m : ℕ) := (m - 1) * (m - 2)

theorem expansion {m : ℕ} (hm : 0 < m) :
    m ^ 2 + 2 = 3 * m + residual m := by
  by_cases h : m = 1
  · subst m; decide
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [residual, show 2 + a - 1 = 1 + a by omega, Nat.add_sub_cancel_left]
  ring

theorem residual_key {p : ℕ × ℕ} (hp : p ∈ keys l) :
    residual (mult l p) =
      (if p = (1,0) then residual (mult l (1,0)) else 0) +
      (if p = (3,2) then residual (mult l (3,2)) else 0) := by
  obtain ⟨v,e⟩ := p
  by_cases h : v = 1
  · subst v
    rw [no_covers hp]
    simp
  by_cases k : (v,e) = (3,2)
  · rw [k]; simp
  simp only [if_neg k, if_neg (show (v,e) ≠ (1,0) by simp [h]), add_zero]
  have b : mult l (v,e) ≤ 2 := ordinary_bound h
    (by rintro he; exact k (Prod.mk.inj he).2)
    (by rintro he; exact k (Prod.mk.inj he).2)
  rw [residual,Nat.sub_eq_zero_of_le b,mul_zero]

private theorem one_residual (l : ℕ) (q : ℕ × ℕ) :
    (∑ p ∈ keys l, if p = q then residual (mult l q) else 0) =
      residual (mult l q) := by
  simp only [Finset.sum_ite_eq',mem_keys]
  split
  · rfl
  rename_i hn
  rw [Nat.eq_zero_of_not_pos hn]
  rfl

theorem chain_residual (l : ℕ) : residual (mult l (3,2)) =
    if l = 7 then 2 else if l = 9 then 6 else 0 := by
  change residual (fibre l 3 2).card = _
  split
  · subst l
    rw [three_at_seven]
    rfl
  rename_i hn
  split
  · subst l
    rw [four_at_nine]
    rfl
  rename_i hk
  have h : (fibre l 3 2).card ≤ 2 := ordinary_bound (by decide)
    (by simp [hn]) (by simp [hk])
  rw [residual,Nat.sub_eq_zero_of_le h,mul_zero]

open HilbertModality.Counts

/-- Number of one-vertex diagrams. -/
def onePoint (l : ℕ) := if l = 1 then 1 else ordered l + trivialCount l

def pairAdjustment (l : ℕ) :=
  residual (onePoint l) + if l = 7 then 2 else if l = 9 then 6 else 0

theorem pairs_eq (l : ℕ) : pairs l + 2 * OrderShape.count l =
    3 * Length.num l + pairAdjustment l := by
  have he : (keys l).card = OrderShape.count l := OrderShape.count_pairs l
  have hk : (∑ p ∈ keys l, residual (mult l p)) = pairAdjustment l := by
    rw [Finset.sum_congr rfl (fun p hp ↦ residual_key hp), Finset.sum_add_distrib,
      one_residual, one_residual, chain_residual, pairAdjustment]
    exact congrArg (fun n ↦ residual n + _) (singleton_count l)
  have h := Finset.sum_congr (s₁ := keys l) rfl
    (fun p hp ↦ expansion ((mem_keys l p).mp hp))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    sum_mult, hk, Finset.sum_const,smul_eq_mul,he,mul_comm _ 2] at h
  exact h

end FiniteHilbert.Symmetry
