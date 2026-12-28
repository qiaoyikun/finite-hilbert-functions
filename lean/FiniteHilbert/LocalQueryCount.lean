import FiniteHilbert.RootMultiplicityTable
import Mathlib.Order.Interval.Finset.Nat

/-! The local tests require at most half the matrix size in extra entries. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def queries (A : Projection n 2) (S : Finset ℂ) : Finset (Σ _ : ℂ, ℕ) :=
  S.sigma (fun t ↦ Finset.Icc 1 (orderAt A t n / 2))

theorem query_mem {S : Finset ℂ} {t : ℂ} {j : ℕ} :
    ⟨t,j⟩ ∈ queries A S ↔ t ∈ S ∧ 1 ≤ j ∧ 2*j ≤ orderAt A t n := by
  simp only [queries,Finset.mem_sigma,Finset.mem_Icc,Nat.le_div_iff_mul_le (by decide : 0 < 2),
    Nat.mul_comm j 2]

theorem query_count (A : Projection n 2) (S : Finset ℂ) :
    (queries A S).card = ∑ t ∈ S, orderAt A t n / 2 := by
  simp [queries,Finset.card_sigma,Nat.card_Icc]

theorem query_parity (h : Regular (tensor A) first) {S : Finset ℂ}
    (ht : ∀ t, determinant A (point t (-1)) = 0 → t ∈ S) :
    2*(queries A S).card + (S.filter fun t ↦ orderAt A t n % 2 = 1).card = n := by
  rw [query_count,Finset.mul_sum,Finset.card_filter,← Finset.sum_add_distrib]
  refine Eq.trans ?_ (order_sum h ht)
  apply Finset.sum_congr rfl
  intro t _
  split <;> omega

theorem query_bound (h : Regular (tensor A) first) {S : Finset ℂ}
    (ht : ∀ t, determinant A (point t (-1)) = 0 → t ∈ S) :
    (queries A S).card ≤ n/2 := by
  have := query_parity h ht
  omega

end FiniteHilbert.SymSq.Minors
