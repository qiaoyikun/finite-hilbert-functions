import FiniteHilbert.MinorMaximum

/-! Inclusions are determined by the upper half, or by one finite table of nullities. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def NullityComparison (h : Regular (tensor A) first) (g : Regular (tensor B) first) : Prop :=
  ∀ t, determinant B (point t (-1)) = 0 → ∀ j, 1 ≤ j → j ≤ n →
    finrank ℂ (LinearMap.ker (shift (op g) t ^ j)) ≤
      finrank ℂ (LinearMap.ker (shift (op h) t ^ j))

theorem ordered_roots (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    (∀ k ≤ n, system A k ≤ system B k) ↔ NullityComparison h g := by
  refine ⟨fun hs t _ j _ _ ↦ nullity_anti h g hs t j,fun he k hk ↦ ?_⟩
  apply (inclusion_test h g hk hk).mpr
  intro t ht
  rw [← coe_orderAt g t hk,← coe_orderAt h t hk,ENat.coe_le_coe]
  apply ((order_pair g t).le_iff (order_pair h t)).mpr _ k hk
  intro j hj
  cases j with
  | zero =>
    rw [pow_zero,pow_zero]
  | succ j => exact he t ht _ (by omega) hj

theorem ordered_upper (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    (∀ k ≤ n, n ≤ 2*k → system A k ≤ system B k) ↔
      ∀ k ≤ n, system A k ≤ system B k := by
  refine ⟨fun hs ↦ (ordered_roots h g).mpr ?_,fun hs k hk _ ↦ hs k hk⟩
  exact fun t _ j hj _ ↦ upper_nullity h g hs t hj

end FiniteHilbert.SymSq.Minors
