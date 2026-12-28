import FiniteHilbert.LongPowerRule
import FiniteHilbert.RootMultiplicityTable
import FiniteHilbert.OrderedMinorSystems

/-! Truncate shifted powers separately at each root. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def ShortPowers (h : Regular (tensor A) first) (g : Regular (tensor B) first) : Prop :=
  ∀ t, determinant B (point t (-1)) = 0 →
    orderAt A t n = orderAt B t n ∧
      ∀ j, 1 ≤ j → 2*j ≤ orderAt B t n →
        finrank ℂ (LinearMap.ker (shift (op g) t ^ j)) ≤
          finrank ℂ (LinearMap.ker (shift (op h) t ^ j))

theorem short_powers_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    (∀ k ≤ n, system A k ≤ system B k) ↔ ShortPowers h g := by
  constructor
  · intro hs t _
    exact ⟨order_match h (hs n le_rfl) t,fun j _ _ ↦ nullity_anti h g hs t j⟩
  intro hs
  apply (ordered_roots h g).mpr
  intro t ht j _ _
  obtain ⟨he,hb⟩ := hs t ht
  exact (order_pair g t).long_power_le (order_pair h t) he.ge hb j

end FiniteHilbert.SymSq.Minors
