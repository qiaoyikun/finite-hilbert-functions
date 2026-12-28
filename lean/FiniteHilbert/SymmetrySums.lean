import FiniteHilbert.SymmetryFrequency
import FiniteHilbert.OrderWeights

/-!
# Weighted sums of the nontrivial symmetry groups

Let w be a weight depending on the number of Hilbert functions that
give a particular order. A weight of zero for an empty fibre extends
the sum over the keys to any proposed pair of counts.
-/

noncomputable section
open HilbertModality FiniteHilbert.Inverse
namespace FiniteHilbert.Symmetry

variable {l : ℕ} {H K : HF}

private theorem single_key (l : ℕ) (w : ℕ → ℕ) (hw : w 0 = 0)
    (q : ℕ × ℕ) (a : ℕ) :
    (∑ p ∈ keys l, if p = q then w (mult l p) * a else 0) = w (mult l q) * a := by
  simp only [Finset.sum_ite_eq',mem_keys]
  split
  · rfl
  rename_i hn
  rw [Nat.eq_zero_of_not_pos hn,hw,zero_mul]

private theorem support (p : ℕ × ℕ) (m : ℕ) (c : ℕ → ℕ) (hc : c 0 = 0) :
    m * c (bits p) =
      (if p = (5,5) then m * c 1 else 0) +
      (if p = (6,6) then m * c 1 else 0) +
      (if p = (13,22) then m * c 1 else 0) +
      (if p = (14,24) then m * c 1 else 0) +
      (if p = (10,13) then m * c 3 else 0) := by
  by_cases h : p = (5,5)
  · rw [h]; simp [bits]
  by_cases i : p = (6,6)
  · rw [i]; simp [bits]
  by_cases j : p = (13,22)
  · rw [j]; simp [bits]
  by_cases k : p = (14,24)
  · rw [k]; simp [bits]
  by_cases t : p = (10,13)
  · rw [t]; simp [bits]
  simp [bits,h,i,j,k,t,hc]

/-- Rank one occurs on four shapes, rank three on just one. -/
theorem weighted (l : ℕ) (w c : ℕ → ℕ) (hw : w 0 = 0) (hc : c 0 = 0) :
    (∑ p ∈ keys l, w (mult l p) * c (bits p)) =
      (((if 12 ≤ l then w 2 else if 6 ≤ l then w 1 else 0) +
        (if l = 12 then w 1 else 0) + (if l = 10 then w 1 else 0) +
        (if 12 ≤ l then w 1 else 0)) * c 1 +
        (if 12 ≤ l then w 1 else 0) * c 3) := by
  simp_rw [fun p ↦ support p (w (mult l p)) c hc,Finset.sum_add_distrib,single_key l w hw]
  rw [five_mult,six_mult,short_mult,long_mult,ten_mult]
  simp only [← add_mul]
  split_ifs <;> first | omega | simp [hw]

/-- The three single contributions at the first appearances in F4,
F7 short and F8 with u = 2. -/
def small (l : ℕ) :=
  (if 6 ≤ l then 1 else 0) + (if l = 10 then 1 else 0) + (if l = 12 then 1 else 0)

def correction (l a : ℕ) := small l + if 12 ≤ l then a else 0

theorem stable {l a : ℕ} (hl : 13 ≤ l) : correction l a = 1 + a := by
  simp [correction,small,show 6 ≤ l by omega,show l ≠ 10 by omega,
    show l ≠ 12 by omega,show 12 ≤ l by omega]

theorem sym_extra (l : ℕ) (w : ℕ → ℕ) (hw : w 0 = 0) (hw' : w 1 = 1) :
    (∑ p ∈ keys l, w (mult l p) * 2 ^ bits p) =
    (∑ p ∈ keys l, w (mult l p)) + correction l (7 + w 2) := by
  let c := fun j : ℕ ↦ 2^j - 1
  have e (p : ℕ × ℕ) :
      w (mult l p) * 2 ^ bits p = w (mult l p) + w (mult l p) * c (bits p) := by
    have h : 0 < 2 ^ bits p := by positivity
    conv_rhs => lhs; rw [← mul_one (w (mult l p))]
    rw [← mul_add,show 1 + c (bits p) = 2 ^ bits p from by unfold c; omega]
  simp_rw [e, Finset.sum_add_distrib, weighted l w c hw rfl]
  simp only [hw', c,correction,small]
  split_ifs <;> omega

end FiniteHilbert.Symmetry
