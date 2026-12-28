import FiniteHilbert.Masks

/-! A diagonal change used in the two rank chains. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {m p r : ℕ}

def tailCoeff (p : ℕ) (t : ℂ) (i : Fin m) := if i.val < p then 1 else t

def scaleTail (m p : ℕ) (t : ℂ) (ht : t ≠ 0) : Vec m ≃ₗ[ℂ] Vec m where
  toFun v i := tailCoeff p t i * v i
  invFun v i := (tailCoeff p t i)⁻¹ * v i
  left_inv v := funext fun i ↦ inv_mul_cancel_left₀ (by unfold tailCoeff; split <;> simp [ht]) _
  right_inv v := funext fun i ↦ mul_inv_cancel_left₀ (by unfold tailCoeff; split <;> simp [ht]) _
  map_add' u v := funext fun i ↦ mul_add _ _ _
  map_smul' a u := funext fun i ↦ mul_left_comm _ _ _

theorem dot_scaleTail (h : p ≤ r) (t : ℂ) (ht : t ≠ 0) (u v : Vec m) :
    dotForm m r (scaleTail m p t ht u) (scaleTail m p t ht v) =
      dotForm m p u v + t ^ 2 * (dotForm m r u v - dotForm m p u v) := by
  simp only [dotForm_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if i.val < r then (tailCoeff p t i * u i) * (tailCoeff p t i * v i) else 0) = _
  by_cases hi : i.val < p
  · simp [tailCoeff, hi, hi.trans_le h]
  by_cases hj : i.val < r
  · simp [tailCoeff, hi, hj]
    ring
  · simp [tailCoeff, hi, hj]

end FiniteHilbert
