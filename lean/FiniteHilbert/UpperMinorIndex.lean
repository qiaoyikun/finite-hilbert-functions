import FiniteHilbert.OperatorHalf
import FiniteHilbert.MinorNullity

/-! Recover every positive power using only orders k with 2k ≥ n. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

def UpperBound (A : Projection n 2) (t : ℂ) (j r : ℕ) : Prop :=
  ∀ k ≤ n, n ≤ 2*k → system A k ≤ localSpace t (j*(n-k)) r

theorem upper_iff (h : Regular (tensor A) first) (t : ℂ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    UpperBound A t j r ↔ r ≤ finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) := by
  refine ⟨?_,fun hr k hk _ ↦ (localBound_iff h t j r).mpr hr k hk⟩
  intro H
  apply (upper_half _ hj _).mp
  intro k hk hn v l
  let w := h.pairing.symm ∘ l
  have hw : h.pairing ∘ w = l := funext fun i ↦ h.pairing.apply_symm_apply (l i)
  rw [← hw,← local_iff (ratio_minor h v w t)]
  exact H k hk hn (mem A v w)

theorem upper_nullity (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hs : ∀ k ≤ n, n ≤ 2*k → system A k ≤ system B k) (t : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    finrank ℂ (LinearMap.ker (shift (op g) t ^ j)) ≤
      finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) :=
  (upper_iff h t hj _).mp fun k hk hn ↦
    (hs k hk hn).trans ((upper_iff g t hj _).mpr le_rfl k hk hn)

end FiniteHilbert.SymSq.Minors
