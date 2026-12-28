import FiniteHilbert.JointFrame
import FiniteHilbert.RowFactors

/-! All polynomial minors are spanned by the minors of a single row frame. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

def allSpace (T : Op K n) (k : ℕ) : Submodule K K[X] :=
  ⨆ v : Fin k → Fin n → K, rowSpace T v

theorem row_le (T : Op K n) (v : Fin k → Fin n → K) : rowSpace T v ≤ allSpace T k :=
  le_iSup (rowSpace T) v

theorem all_mem (T : Op K n) (v : Fin k → Fin n → K) (l : Fin k → Cov K n) :
    operatorMinor T v l ∈ allSpace T k := row_le T v (row_mem T v l)

theorem all_le {M : Submodule K K[X]} : allSpace T k ≤ M ↔
    ∀ (v : Fin k → Fin n → K) l, operatorMinor T v l ∈ M := by
  refine ⟨fun h v l ↦ h (all_mem T v l),fun h ↦ iSup_le fun v ↦ ?_⟩
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (h v))

variable [IsAlgClosed K]

theorem one_frame (T : Op K n) (hk : k ≤ n) :
    ∃ v : Fin k → Fin n → K, ∃ d, DualFrame v d ∧ allSpace T k = rowSpace T v := by
  obtain ⟨v,d,hd,h⟩ := joint_frame T hk
  refine ⟨v,d,hd,le_antisymm (all_le.mpr fun u l ↦ ?_) (row_le ..)⟩
  exact (row_local hd _).mpr ⟨operator_degree ..,fun t r ht ↦ h t r ht u l⟩

theorem full_span (T : Op K n) (hk : k ≤ n) (p : K[X]) :
    p ∈ allSpace T k ↔ p.natDegree ≤ k ∧
      ∀ t : K, ∀ r : ℕ, (∀ (v : Fin k → Fin n → K) l,
        (X - C t)^r ∣ operatorMinor T v l) → (X - C t)^r ∣ p := by
  obtain ⟨v,d,hd,heq⟩ := one_frame T hk
  rw [heq,row_local hd]
  refine and_congr_right fun _ ↦ ⟨fun h t r hr ↦ h t r (hr v),fun h t r hr ↦ h t r ?_⟩
  intro w l
  have hw := all_mem T w l
  rw [heq] at hw
  exact row_dvd hr hw

end FiniteHilbert.PencilIndex
