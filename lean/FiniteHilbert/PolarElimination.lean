import FiniteHilbert.PencilPivotSearch

/-! Eliminate both pivots by their determinant. No division occurs in the integer rows. -/
open HilbertModality Module FiniteHilbert.IntegralTable
namespace FiniteHilbert.SymSq.Columns

variable {n r : ℕ} {C : Columns n} {A : Projection n 2} {d : ℂ}
variable {a : Classes [1,n,2]} {B : Projection n r}
variable {p q : Sym2 (Fin n)}

def eliminate (C : Columns n) (p q x t : Sym2 (Fin n)) : ℤ :=
  (if t = x then C.minor p q else 0) -
    (if x = p then C.minor t q else 0) - (if x = q then C.minor p t else 0)

theorem eliminate_p (C : Columns n) (p q x : Sym2 (Fin n)) :
    C.eliminate p q x p = 0 := by
  have h : C.minor p p = 0 := by unfold minor; ring
  simp [eliminate,h,eq_comm]

theorem eliminate_q (C : Columns n) (p q x : Sym2 (Fin n)) :
    C.eliminate p q x q = 0 := by
  have h : C.minor q q = 0 := by unfold minor; ring
  simp [eliminate,h,eq_comm]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {w : Sym2 (Fin n) → V}

theorem minor_zero (h : ∀ i, ∑ t, (C.weighted t i : ℂ) • w t = 0)
    (q : Sym2 (Fin n)) : ∑ t, (C.minor t q : ℂ) • w t = 0 := by
  calc
    _ = (C.weighted q 1 : ℂ) • (∑ t, (C.weighted t 0 : ℂ) • w t) -
        (C.weighted q 0 : ℂ) • (∑ t, (C.weighted t 1 : ℂ) • w t) := by
      rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      simp only [minor,Int.cast_sub,Int.cast_mul,sub_smul,smul_smul,mul_comm]
    _ = _ := by rw [h,h,smul_zero,smul_zero,sub_zero]

theorem eliminate_sum (h : ∀ i, ∑ t, (C.weighted t i : ℂ) • w t = 0) (hp : p ≠ q)
    (x : Sym2 (Fin n)) :
    (∑ t : Keep p q, (C.eliminate p q x t.val : ℂ) • w t.val) =
      (C.minor p q : ℂ) • w x := by
  have he (t) : C.minor p t = -C.minor t p := by unfold minor; ring
  have hh := split_sum hp (fun t ↦ (C.eliminate p q x t : ℂ) • w t)
  simp only [eliminate_p,eliminate_q,Int.cast_zero,zero_smul,zero_add] at hh
  rw [← hh]
  simp only [eliminate,Int.cast_sub,sub_smul,Finset.sum_sub_distrib]
  rw [show (∑ t, (↑(if t = x then C.minor p q else 0) : ℂ) • w t) =
      (C.minor p q : ℂ) • w x from by simp [ite_smul]]
  have hm : (∑ t, (C.minor p t : ℂ) • w t) = 0 := by
    simp only [he,Int.cast_neg,neg_smul,Finset.sum_neg_distrib,minor_zero h,neg_zero]
  by_cases h₁ : x = p <;> by_cases h₂ : x = q <;> simp [h₁,h₂,minor_zero h,hm]

end FiniteHilbert.SymSq.Columns
