import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.Ring

/-!
# Separating weights for a finite radical filtration

Use the exponent vector as a string of base-(e+2) digits, with total
degree in a more significant position. The score is additive on all
monomials, and injective through degree e.
-/

namespace FiniteHilbert.Monomial

abbrev Word (n : ℕ) := Multiset (Fin n)

variable {n e : ℕ} {a b : Word n}

private theorem digits_add (m : ℕ) (f g : Fin n → ℕ) :
    Nat.ofDigits m (List.ofFn fun i ↦ f i + g i) =
      Nat.ofDigits m (List.ofFn f) + Nat.ofDigits m (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,Nat.ofDigits_cons]
    rw [ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)]
    ring

def digits (e : ℕ) (a : Word n) : ℕ :=
  Nat.ofDigits (e+2) (List.ofFn fun i ↦ a.count i)

def weight (e : ℕ) (a : Word n) : ℕ := digits e a + (e+2)^n * a.card

theorem weight_add (e : ℕ) (a b : Word n) :
    weight e (a+b) = weight e a + weight e b := by
  simp only [weight,digits,Multiset.card_add,Multiset.count_add]
  rw [digits_add _ (fun i ↦ a.count i) (fun i ↦ b.count i)]
  ring

private theorem digits_small (ha : a.card ≤ e) :
    ∀ z ∈ List.ofFn (fun i ↦ a.count i), z < e + 2 := by
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  have := Multiset.count_le_card i a
  omega

theorem digits_lt (ha : a.card ≤ e) : digits e a < (e+2)^n := by
  simpa [digits] using Nat.ofDigits_lt_base_pow_length (by omega : 1 < e+2)
    (digits_small ha)

theorem degree_lt_weight (ha : a.card ≤ e) :
    weight e a < (e+2)^n * (a.card+1) := by
  rw [weight,mul_add,mul_one,add_comm (digits e a)]
  exact Nat.add_lt_add_left (digits_lt ha) _

theorem weight_bound (ha : a.card ≤ e) : weight e a < (e+2)^n * (e+1) :=
  (degree_lt_weight ha).trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ ha))

theorem card_le (hb : b.card ≤ e) (h : weight e a ≤ weight e b) : a.card ≤ b.card := by
  by_contra! hl
  have := (degree_lt_weight hb).trans_le (Nat.mul_le_mul_left ((e+2)^n) hl)
  exact h.not_gt (this.trans_le (Nat.le_add_left _ _))

theorem weight_injective (ha : a.card ≤ e) (hb : b.card ≤ e)
    (h : weight e a = weight e b) : a = b := by
  have hc := le_antisymm (card_le hb h.le) (card_le ha h.ge)
  rw [weight,weight,hc] at h
  have hd := Nat.ofDigits_inj_of_len_eq (by omega : 1 < e+2)
    (by simp) (digits_small ha) (digits_small hb) (Nat.add_right_cancel h)
  exact Multiset.ext.mpr (fun i ↦ congrFun (List.ofFn_injective hd) i)

end FiniteHilbert.Monomial
