import FiniteHilbert.MinorOrderInclusion
import FiniteHilbert.CommonOrderSupport

/-! Test inclusion on the roots of just the containing pencil. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

variable {m : ℕ} {P : Projection m 2}

theorem inclusion_test (h : Regular (tensor A) first) (g : Regular (tensor P) first)
    (hk : k ≤ n) (hj : k ≤ m) :
    system A k ≤ system P k ↔ ∀ t, determinant P (point t (-1)) = 0 →
      commonOrder t (system P k) ≤ commonOrder t (system A k) := by
  rw [system_le_iff h g hk hj]
  refine ⟨fun he t _ ↦ he t,fun he t ↦ ?_⟩
  by_cases ht : determinant P (point t (-1)) = 0
  · exact he t ht
  rw [order_off g hj ht]
  exact zero_le _

theorem inclusion_set (g : Regular (tensor P) first) :
    ∃ S : Finset ℂ, S.card ≤ m ∧ ∀ {n} {A : Projection n 2},
      Regular (tensor A) first → ∀ k ≤ n, k ≤ m →
        (system A k ≤ system P k ↔ ∀ t ∈ S,
          commonOrder t (system P k) ≤ commonOrder t (system A k)) := by
  obtain ⟨S,hs,he⟩ := det_support g
  refine ⟨S,hs,fun h k hk hj ↦ ?_⟩
  simp only [he,inclusion_test h g hk hj]

end FiniteHilbert.SymSq.Minors
