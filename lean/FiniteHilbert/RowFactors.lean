import FiniteHilbert.RowSpaceCriterion
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Test common factors one root at a time. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin k → Fin n → K} {d : Fin k → Cov K n}

theorem of_linear_factors [IsAlgClosed K] {p q : K[X]} (hq : q ≠ 0)
    (h : ∀ t : K, ∀ r : ℕ, (X - C t)^r ∣ q → (X - C t)^r ∣ p) : q ∣ p := by
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  classical
  rw [Splits.dvd_iff_roots_le_roots (IsAlgClosed.splits q) hq hp,Multiset.le_iff_count]
  intro t
  rw [count_roots,count_roots,le_rootMultiplicity_iff hp]
  exact h t _ (pow_rootMultiplicity_dvd q t)

theorem row_local [IsAlgClosed K] (hd : DualFrame v d) (p : K[X]) :
    p ∈ rowSpace T v ↔ p.natDegree ≤ k ∧
      ∀ t : K, ∀ r : ℕ, (∀ l, (X - C t)^r ∣ operatorMinor T v l) → (X - C t)^r ∣ p := by
  rw [row_iff hd]
  refine and_congr_right fun _ ↦ ⟨fun h t r ↦ h _,?_⟩
  intro h q hq
  have hn : q ≠ 0 := by
    intro e
    have he := hq d
    rw [e,zero_dvd_iff] at he
    have ht := hd.top T
    rw [he,coeff_zero] at ht
    exact zero_ne_one ht
  exact of_linear_factors hn fun t r hr ↦ h t r fun l ↦ hr.trans (hq l)

end FiniteHilbert.PencilIndex
