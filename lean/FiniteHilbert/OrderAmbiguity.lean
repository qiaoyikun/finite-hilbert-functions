import FiniteHilbert.OrderExcess
import HilbertModality.CountBounds

/-!
# Three to five ambiguous orders

Subtracting the distinct-order count from the finite count eliminates
the full-truncation search. Only parity and a square test survive.
-/

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Inverse

/-- The periodic formula for the finite term alone starts at 17. -/
theorem plain_from_seventeen {l : ℕ} (hl : 17 ≤ l) :
    plain l = l + 5 + (l-3)/4 + bit (l%2 = 0 ∧ l%6 ≠ 0) := by
  have hp (b : ℕ) (hb : b ≤ 16) : point b l = 0 := if_neg (by omega : l ≠ b)
  have hr (b : ℕ) (hb : b ≤ 12) : ray b 1 l = 1 := if_pos ⟨by omega, Nat.mod_one _⟩
  simp (disch := decide) only [plain,hp,hr,trivialCount,num4,num10]
  simp only [bit, show 2 ≤ l by omega,show 3 ≤ l by omega,show 5 ≤ l by omega,
    show 8 ≤ l by omega, true_and, if_true]
  omega

theorem plain_at_sixteen : plain 16 = 26 := by decide

theorem plain_difference {l : ℕ} (hl : 17 ≤ l) :
    plain l = OrderShape.count l + 3 + l%2 := by
  rw [plain_from_seventeen hl, OrderShape.count_formula _ (by omega), bit]
  split_ifs <;> omega

theorem ambiguous_formula {l : ℕ} (hl : 17 ≤ l) :
    (ambiguous l).card = 3 + l%2 + Q l := by
  have h := count_decomposition l
  rw [Length.num_eq,numFinite,plain_difference hl,square_large (by omega),correction,
    if_neg (by omega),if_neg (by omega)] at h
  omega

theorem ambiguous_square {l : ℕ} (hl : 17 ≤ l) :
    (ambiguous l).card = 4 + l%2 ↔ IsSquare (8*l+9) := by
  rw [ambiguous_formula hl, ← Q_square]
  omega

theorem ambiguous_bounds {l : ℕ} (hl : 17 ≤ l) :
    3 ≤ (ambiguous l).card ∧ (ambiguous l).card ≤ 5 := by
  rw [ambiguous_formula hl]
  have := Q_le l
  omega

theorem ambiguous_extrema : (ambiguous 18).card = 3 ∧ (ambiguous 35).card = 5 := by
  rw [ambiguous_formula (by decide : 17 ≤ 18),ambiguous_formula (by decide : 17 ≤ 35)]
  decide

/-- Numbers of ambiguous orders and recoverable functions at every length. -/
def ambiguousCount (l : ℕ) : ℕ :=
  if 17 ≤ l then 3 + l%2 + Q l
  else plain l + squareCount l - OrderShape.count l - correction l

def recoverableCount (l : ℕ) := OrderShape.count l - ambiguousCount l

theorem ambiguousCount_eq (l : ℕ) : ambiguousCount l = (ambiguous l).card := by
  unfold ambiguousCount
  split
  · exact (ambiguous_formula (by assumption)).symm
  have h := count_decomposition l
  rw [Length.num_eq,numFinite] at h
  omega

theorem recoverableCount_eq (l : ℕ) : recoverableCount l = (recoverable l).card := by
  rw [recoverableCount,ambiguousCount_eq,← recovery_partition]
  omega

theorem unrecoverable_formula {l : ℕ} (h : 17 ≤ l) :
    Length.num l - (recoverable l).card = ordered l + 2 * (ambiguous l).card := by
  rw [count_decomposition,← recovery_partition,correction,if_neg (by omega),if_neg (by omega)]
  omega

end FiniteHilbert.Inverse
