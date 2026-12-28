import FiniteHilbert.DiagonalCoefficients

/-!
# Only scalar diagonal matrices preserve the coefficient subspace
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable {n : ℕ} (hr : 2 ≤ r) (hn : r < n)

variable {w : Vec n}

theorem row_value (h : r ≤ n) {a : Fin r} {c : Vec r}
    (he : ∀ i, code r n c i = coefficient a i * w i) :
    c = w (a.castLE h) • basisVector a := by
  funext b
  have hb := he (b.castLE h)
  rw [code_front,front_value,axis_delta] at hb
  rw [hb,Pi.smul_apply,axis_delta,smul_eq_mul]
  by_cases hb' : b = a <;> simp [hb']

theorem constant_weights (hr : 0 < r) (hn : r < n)
    (he : ∀ a : Fin r, ∃ c, ∀ i, code r n c i = coefficient a i * w i) :
    ∃ t, ∀ i, w i = t := by
  have eq (a : Fin r) (j : Fin n) (hj : r ≤ j.val) : w j = w (a.castLE hn.le) := by
    obtain ⟨c,hc⟩ := he a
    have h := hc j
    rw [row_value hn.le hc,map_smul,Pi.smul_apply,code_axis,smul_eq_mul,mul_comm] at h
    exact (mul_left_cancel₀ (back_ne a hj) h).symm
  let b : Fin n := ⟨r,hn⟩
  refine ⟨w b,fun i ↦ ?_⟩
  by_cases hi : i.val < r
  · exact (eq ⟨_,hi⟩ b le_rfl).symm
  let a : Fin r := ⟨0,hr⟩
  exact (eq a i (le_of_not_gt hi)).trans (eq a b le_rfl).symm

end FiniteHilbert.Terminal
