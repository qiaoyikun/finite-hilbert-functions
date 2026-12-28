import FiniteHilbert.SmallMinorRule
import FiniteHilbert.RootMultiplicityTable

/-! Read at most half the local multiplicity in addition to the determinant. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def ShortOrders (A B : Projection n 2) : Prop :=
  ∀ t, determinant B (point t (-1)) = 0 →
    orderAt A t n = orderAt B t n ∧
      ∀ b, 1 ≤ b → 2*b ≤ orderAt B t n → orderAt B t (n-b) ≤ orderAt A t (n-b)

theorem short_orders_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    (∀ k ≤ n, system A k ≤ system B k) ↔ ShortOrders A B := by
  constructor
  · intro hs t _
    refine ⟨order_match h (hs n le_rfl) t,fun b _ _ ↦ ?_⟩
    have hk := Nat.sub_le n b
    rw [← ENat.coe_le_coe,coe_orderAt g t hk,coe_orderAt h t hk]
    exact (system_le_iff h g hk hk).mp (hs _ hk) t
  intro hs k hk
  apply (inclusion_test h g hk hk).mpr
  intro t ht
  rw [← coe_orderAt h t hk,← coe_orderAt g t hk,ENat.coe_le_coe]
  obtain ⟨he,hb⟩ := hs t ht
  apply (order_pair g t).small_le (order_pair h t) _ k hk
  intro i hi hc
  rcases hi.eq_or_lt with hi'|hi'
  · rw [hi',he]
  rw [he] at hc
  simpa only [Nat.sub_sub_self hi] using hb (n-i) (by omega) hc

end FiniteHilbert.SymSq.Minors
