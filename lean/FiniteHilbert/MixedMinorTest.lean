import FiniteHilbert.ShortSignatures
import FiniteHilbert.RootOrderCriterion
import FiniteHilbert.MinorMaximum

/-! Choose the short table independently at each root. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def MixedTest (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) : Prop :=
  ∀ t, determinant A (point t (-1)) = 0 →
    orderAt A t n = orderAt B t n ∧
      if mode t then
        ∀ j, 1 ≤ j → 2*j ≤ orderAt A t n →
          finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) =
            finrank ℂ (LinearMap.ker (shift (op g) t ^ j))
      else
        ∀ b, 1 ≤ b → 2*b ≤ orderAt A t n →
          orderAt A t (n-b) = orderAt B t (n-b)

theorem mixed_test_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) : MixedTest h g mode ↔ RootTest A B := by
  have hp (t) (he : orderAt A t n = orderAt B t n) :=
    (order_pair h t).short_powers (order_pair g t) he
  have hv (t) (he : orderAt A t n = orderAt B t n) :=
    (order_pair h t).short_values (order_pair g t) he
  constructor
  · intro ht t hr k hk _
    obtain ⟨he,hs⟩ := ht t hr
    rw [← coe_orderAt h t hk,← coe_orderAt g t hk]
    split at hs
    · rw [(hp t he).mpr hs k hk]
    rw [(hv t he).mpr hs k hk]
  intro ht t _
  have hu (i) (_ : i ≤ n) : orderAt A t i = orderAt B t i := by
    rw [orderAt,orderAt,(root_systems h g).mp ht i]
  have he := hu n le_rfl
  refine ⟨he,?_⟩
  split
  · exact (hp t he).mp hu
  exact (hv t he).mp hu

theorem mixed_congruence (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) : MixedTest h g mode ↔
      ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) :=
  (mixed_test_iff h g mode).trans (root_iff h g)

end FiniteHilbert.SymSq.Minors
