import FiniteHilbert.LongScalarCenter
import FiniteHilbert.WeightDescent

/-! Normalize the coefficients without making a choice of ordered roots over the base. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}


/-- The relation records all multipliers, even for lists with extra symmetries. -/
def dilation (u : Vec r) (σ : ℂ ≃+* ℂ) (w : ℂ) : Prop :=
  w ≠ 0 ∧ ∃ s : Equiv.Perm (Fin r), (σ ∘ u) ∘ s = fun i ↦ w*u i

theorem exists_dilation (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2)
    (hu : ∑ i, u i = 0) {σ : ℂ ≃+* ℂ}
    (hs : twistOrder σ _ (algebra hd hl.le u) = algebra hd hl.le u) :
    ∃ w, dilation u σ w := by
  rw [twist_algebra] at hs
  obtain ⟨t,w,s,hw,h⟩ := (algebra_eq hd hl hr).mp hs.symm
  exact ⟨w,hw,s,no_translation hu (by simp [← map_sum,hu]) s h⟩

theorem coeff_weight (u : Vec r) (i : ℕ) :
    Weights.HasWeight (dilation u) (r-i) ((split u).coeff i) := by
  rintro σ w ⟨hw,s,hs⟩
  have h : (split u).map σ.toRingHom = (split u).scaleRoots w := by
    rw [← split_scale u hw,← hs,split_perm]
    simp [split,Polynomial.map_prod]
  change σ.toRingHom _ = _
  rw [← coeff_map,h,coeff_scaleRoots,split_degree,mul_comm]

theorem fixed_split (u : Vec r) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ σ w, dilation u σ w →
      (split (fun i ↦ b*u i)).map σ.toRingHom = split (fun i ↦ b*u i) := by
  obtain ⟨a,ha,h⟩ := Weights.normalize (dilation u)
  refine ⟨a⁻¹,inv_ne_zero ha,fun σ w hs ↦ ?_⟩
  ext i
  rw [coeff_map,split_scale u (inv_ne_zero ha),coeff_scaleRoots,split_degree,inv_pow,
    ← div_eq_mul_inv]
  exact h _ _ (coeff_weight u i) σ w hs

end FiniteHilbert.LongScalar
