import FiniteHilbert.FixedClosureCriterion
import FiniteHilbert.ShortPowerTable
import FiniteHilbert.ShortOrderTable

/-! Select the kind of inequality independently at every root. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open FiniteHilbert.Operator
open scoped ENat

def MixedLE (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) : Prop :=
  ∀ t, determinant A (point t (-1)) = 0 →
    orderAt A t n = orderAt B t n ∧
      if mode t then
        ∀ j, 1 ≤ j → 2*j ≤ orderAt A t n →
          finrank ℂ (ker (shift (op h) t ^ j)) ≤ finrank ℂ (ker (shift (op g) t ^ j))
      else
        ∀ b, 1 ≤ b → 2*b ≤ orderAt A t n → orderAt A t (n-b) ≤ orderAt B t (n-b)

theorem mixed_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) : Limit A B ↔ MixedLE h g mode := by
  rw [limit_iff h g]
  constructor
  · intro hs t ht
    obtain ⟨he,hp⟩ := (short_powers_iff g h).mp hs t ht
    refine ⟨he.symm,?_⟩
    split
    · exact hp
    exact ((short_orders_iff g h).mp hs t ht).2
  intro hm k hk
  apply (inclusion_test g h hk hk).mpr
  intro t ht
  obtain ⟨he,hb⟩ := hm t ht
  rw [← coe_orderAt h t hk,← coe_orderAt g t hk,ENat.coe_le_coe]
  split at hb
  · exact ((order_pair h t).le_iff (order_pair g t)).mpr
      (fun j _ ↦ (order_pair h t).long_power_le (order_pair g t) he.le hb j) k hk
  apply (order_pair h t).small_le (order_pair g t) _ k hk
  intro i hi hc
  rcases hi.eq_or_lt with hi'|hi'
  · rw [hi',he]
  rw [← he] at hc
  simpa only [Nat.sub_sub_self hi] using hb (n-i) (by omega) hc

end FiniteHilbert.SymSq.Fixed
