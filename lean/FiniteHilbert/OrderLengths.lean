import FiniteHilbert.OrderShape
import FiniteHilbert.Length

/-!
# Lengths at which each finite order occurs

The singleton and every longer chain are already supplied by the
field, F1 and F2. The five-vertex order has representatives at every
length from six onwards. All other non-chain parameters are unique.
-/

open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.OrderShape

/-- Exact condition for an order to occur at a specified algebra length. -/
def allowed (l : ℕ) : OrderShape → Prop
  | .chain n => (n = 1 ∧ 1 ≤ l) ∨ (2 ≤ n ∧ n+2 ≤ l)
  | .ladder t => (t = 1 ∧ 6 ≤ l) ∨ (2 ≤ t ∧ l = 2*t+4)
  | .triangle t => 2 ≤ t ∧ 4*t+3 ≤ l
  | .sevenShort => l = 10
  | .sevenLong => 12 ≤ l
  | .eightB => l = 12
  | .eightC => l = 15
  | .pencil => l = 6 ∨ l = 8
  | .nineTail => 7 ≤ l
  | .layers m => (m+2)%3 ≠ 1 ∧ l = 2*m+8
  | .twelve => 12 ≤ l

theorem allowed_row {H : HF} (r : Row H) : allowed H.sum r.orderShape := by
  cases r
  case f1 n e hn he =>
    exact .inl ⟨rfl, by simp [fullSequence]⟩
  case f3 n hn =>
    have h : 3 ≤ (n+1).choose 2 :=
      (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose _ (by omega))
    simp only [Row.orderShape,allowed,List.sum_cons,List.sum_nil]
    omega
  case f4long t s ht hs =>
    simp only [Row.orderShape,List.sum_append,sum_block,List.sum_cons,List.sum_nil]
    split <;> simp only [allowed, true_and] <;> omega
  all_goals simp only [Row.orderShape,allowed,List.sum_append,sum_block,List.sum_cons,
    List.sum_nil, true_and]; omega

def Occurs (l : ℕ) (d : OrderShape) : Prop :=
  ∃ H : HF, ∃ r : Row H, H.sum = l ∧ r.orderShape = d

private theorem witness {l : ℕ} {d : OrderShape} {H : HF} (r : Row H)
    (h : H.sum = l) (e : r.orderShape = d) : Occurs l d :=
  ⟨H,r,h,e⟩

theorem of_allowed {l : ℕ} {d : OrderShape} (h : allowed l d) : Occurs l d := by
  cases d <;> simp only [allowed] at h
  case chain n =>
    rcases h with ⟨rfl,hl⟩ | ⟨hn,hl⟩
    · by_cases e : l = 1
      · exact witness Row.field e.symm rfl
      exact witness (Row.f1 (l-1) 1 (by omega) le_rfl) (by rw [full_length,pascal_one]; omega) rfl
    exact witness (Row.f2 n (l-n-1) hn (by omega)) (by simp; omega) rfl
  case ladder t =>
    rcases h with ⟨rfl,hl⟩ | ⟨ht,rfl⟩
    · by_cases e : l = 6
      · exact witness (Row.f4one 1 le_rfl) e.symm rfl
      exact witness (Row.f4long 1 (l-5) le_rfl (by omega)) (by simp; omega) rfl
    exact witness (Row.f4one t (by omega)) (by simp; omega) rfl
  case triangle t =>
    refine witness (Row.f4long t (l-2*t-3) (by omega) (by omega)) (by simp; omega) ?_
    rw [Row.orderShape, if_neg (by omega)]
  case sevenShort => exact witness Row.f7short h.symm rfl
  case sevenLong => exact witness (Row.f7long (l-8) (by omega)) (by simp; omega) rfl
  case eightB => exact witness Row.f8b h.symm rfl
  case eightC => exact witness Row.f8c h.symm rfl
  case pencil =>
    rcases h with rfl | rfl
    · exact witness Row.f9zero rfl rfl
    · exact witness Row.f11a rfl rfl
  case nineTail => exact witness (Row.f9tail (l-6) (by omega)) (by simp; omega) rfl
  case layers m => exact witness (Row.f10 m h.1) (by simp; omega) rfl
  case twelve => exact witness (Row.f12 (l-10) (by omega)) (by simp; omega) rfl

theorem occurs_iff (l : ℕ) (d : OrderShape) : Occurs l d ↔ allowed l d := by
  refine ⟨?_,of_allowed⟩
  rintro ⟨H,r,rfl,rfl⟩
  exact allowed_row r

end FiniteHilbert.OrderShape
