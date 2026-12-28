import FiniteHilbert.FiniteMinorOrder

/-! Recover all common orders from the shifted kernel dimensions. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

theorem order_pair (h : Regular (tensor A) first) (t : ℂ) :
    MinimumPair n (orderAt A t) (fun j ↦ finrank ℂ (LinearMap.ker (shift (op h) t ^ j))) :=
  operator_pair _ (fun _ ↦ orderAt_exact h t)

theorem maximum_formula (h : Regular (tensor A) first) (t : ℂ) (hk : k ≤ n) :
    commonOrder t (system A k) =
      (((Finset.range (n+1)).sup (fun j ↦
        finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) - j*(n-k)) : ℕ) : ℕ∞) := by
  rw [← coe_orderAt h t hk,(order_pair h t).inverse hk]

theorem profile_pair (h : Regular (tensor A) first) {L : Segre.Blocks ℂ}
    (hl : Records (op h) L) (t : ℂ) : MinimumPair n (orderAt A t) (profile L t) := by
  rw [funext (hl.eqn t)]
  exact order_pair h t

theorem profile_order (h : Regular (tensor A) first) {L : Segre.Blocks ℂ}
    (hl : Records (op h) L) (t : ℂ) (hk : k ≤ n) :
    orderAt A t k = (Finset.range (n+1)).sup (fun j ↦ profile L t j - j*(n-k)) :=
  (profile_pair h hl t).inverse hk

end FiniteHilbert.SymSq.Minors
