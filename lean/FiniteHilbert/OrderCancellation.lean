import FiniteHilbert.OneDirect
import FiniteHilbert.OrderQuotient
import HilbertModality.CountAtMostOne

/-!
# Cancellation between finite orders and modality-one functions

The number of unlabelled finite orders and the number of Hilbert
functions of modality one have opposite floor terms. Their sum
retains just the divisibility correction of period three.
-/

open HilbertModality.Counts
namespace FiniteHilbert.CountReduction

variable {l : ℕ}

/-- An alternative to a second comparison of twelve consecutive values. -/
theorem plain_and_one (hl : 31 ≤ l) : plain l + g l = mainTerm l := by
  have h := direct hl
  rw [plain_large hl,mainTerm]
  simp only [bit,Nat.odd_iff,Nat.dvd_iff_mod_eq_zero] at h ⊢
  split_ifs at * <;> omega

theorem combined (hl : 31 ≤ l) : a l = formula l := by
  rw [a_eq,f_eq,numFinite,square_large (by omega),formula,← plain_and_one hl]
  ac_rfl

theorem cancellation (hl : 31 ≤ l) :
    Nat.card (OrderShape.Types l) + g l = 2*l + 5 + bit (3 ∣ l) := by
  rw [OrderShape.number_of_orders _ (by omega)]
  have h := direct hl
  simp only [bit,Nat.dvd_iff_mod_eq_zero] at h ⊢
  split_ifs at * <;> omega

theorem at_thirty : Nat.card (OrderShape.Types 30) = 38 ∧ g 30 = 29 :=
  ⟨(OrderShape.count_types 30).trans (by decide),g_sharp.1⟩

theorem cancellation_cutoff (N : ℕ) :
    (∀ l ≥ N, Nat.card (OrderShape.Types l) + g l = 2*l + 5 + bit (3 ∣ l)) ↔
      31 ≤ N := by
  refine ⟨fun h ↦ ?_,fun h _ hl ↦ cancellation (h.trans hl)⟩
  by_contra hn
  have e := h 30 (by omega)
  rw [at_thirty.1,at_thirty.2] at e
  exact (by decide : 38 + 29 ≠ 2*30 + 5 + bit (3 ∣ 30)) e

noncomputable def orderCorrection (l : ℕ) : ℤ :=
  4 * (Nat.card (OrderShape.Types l) : ℤ) - 5*l

theorem order_marker (hl : 16 ≤ l) : orderCorrection l = 4 ↔ 12 ∣ l := by
  rw [orderCorrection, OrderShape.number_of_orders _ hl]
  split_ifs <;> omega

theorem order_period (t : ℕ) :
    (∃ N, ∀ l ≥ N, orderCorrection (l+t) = orderCorrection l) ↔ 12 ∣ t := by
  apply period_iff orderCorrection 4 (m := 16) (by decide) _ (fun _ h ↦ order_marker h)
  intro l hl
  rw [orderCorrection, orderCorrection, OrderShape.shift _ hl]
  omega

noncomputable def totalCorrection (l : ℕ) : ℤ :=
  ((Nat.card (OrderShape.Types l) + g l : ℕ) : ℤ) - 2*l

theorem total_correction (hl : 31 ≤ l) :
    totalCorrection l = 5 + (bit (3 ∣ l) : ℤ) := by
  rw [totalCorrection,cancellation hl]
  omega

theorem total_period (t : ℕ) :
    (∃ N, ∀ l ≥ N, totalCorrection (l+t) = totalCorrection l) ↔ 3 ∣ t := by
  apply period_iff totalCorrection 6 (m := 31) (by decide)
  · intro l hl
    rw [total_correction hl,total_correction (by omega)]
    simp only [bit]
    split_ifs <;> omega
  intro l hl
  rw [total_correction hl,bit]
  split <;> omega

end FiniteHilbert.CountReduction
