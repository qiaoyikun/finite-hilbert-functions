import FiniteHilbert.OperatorPivot

/-! Cofactor identities at a constant pivot. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin (k+1) → Fin n → K} {d : Fin (k+1) → Cov K n}

theorem DualFrame.delete (hd : DualFrame v d) (i : Fin (k+1)) (c : Fin (k+1) → K) :
    DualFrame (pivotRows v i c ∘ i.succAbove) (d ∘ i.succAbove) := by
  intro j b
  simp [pivotRows,hd i,hd (i.succAbove j),Fin.succAbove_ne,Ne.symm (i.succAbove_ne b)]

theorem column_expansion (i : Fin (k+1)) (a : Cov K n)
    (ha : ∀ j, a (v j) = 0) (hb : ∀ j, a (T (v j)) = if j = i then -1 else 0)
    (l : Fin k → Cov K n) :
    operatorMinor T v (Fin.cons a l) =
      (-1 : K)^i.val • operatorMinor T (v ∘ i.succAbove) l := by
  rw [operatorMinor,Matrix.det_succ_column_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have he : extend a (relation T (v i)) = 1 := by simp [relation,extend_lift,ha,hb]
    simp only [Matrix.of_apply,Fin.cons_zero,he,mul_one,← C_mul',map_pow,map_neg,map_one]
    congr 1
  intro j _ hj
  simp [relation,extend_lift,ha,hb,hj]

theorem cofactor_dvd (i : Fin (k+1)) {p : K[X]}
    (h : ∀ l, p ∣ operatorMinor T (v ∘ i.succAbove) l) (l : Fin (k+1) → Cov K n) :
    p ∣ operatorMinor T v l := by
  rw [operatorMinor,Matrix.det_succ_row _ i]
  exact Finset.dvd_sum fun b _ ↦ dvd_mul_of_dvd_right (h (l ∘ b.succAbove)) _

end FiniteHilbert.PencilIndex
