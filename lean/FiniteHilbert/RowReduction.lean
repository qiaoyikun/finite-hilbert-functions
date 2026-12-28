import FiniteHilbert.OperatorCofactors

/-! The two row spaces have the same common divisors. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin (k+1) → Fin n → K} {d : Fin (k+1) → Cov K n}

theorem reduce_rows (hd : DualFrame v d) (h : ¬ StableRows T v) :
    ∃ (u : Fin k → Fin n → K) (f : Fin k → Cov K n), DualFrame u f ∧
      rowSpace T u ≤ rowSpace T v ∧
      ∀ p : K[X], (∀ l, p ∣ operatorMinor T u l) → ∀ l, p ∣ operatorMinor T v l := by
  obtain ⟨i,a,c,hc,ha,hb⟩ := choose_pivot h
  refine ⟨_,_,hd.delete i c,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply ((rowSpace T v).smul_mem_iff (pow_ne_zero i.val (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))).mp
    rw [← column_expansion i a ha hb,pivot_minor T i c hc]
    exact row_mem _ _ _
  intro p hp l
  rw [← pivot_minor T i c hc]
  exact cofactor_dvd i hp l

end FiniteHilbert.PencilIndex
