import FiniteHilbert.LongScalarCriterion
import FiniteHilbert.LongScalarRoots

/-! An affine map must match roots with their multiplicities. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

theorem shift_eval (v : Vec l) (τ w z : ℂ) (hw : w ≠ 0) :
    (split v).eval (τ+w*z) =
      w^l * (split (fun i ↦ (v i-τ)/w)).eval z := by
  simp only [split_eval]
  rw [show w^l = ∏ _ : Fin l, w by simp,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_sub,mul_div_cancel₀ _ hw]; ring

theorem affine_split_necessary (h : Affine (split u) (split v)) :
    ∃ τ w : ℂ, w ≠ 0 ∧ split u = split (fun i ↦ (v i-τ)/w) := by
  obtain ⟨τ,w,c,hw,hc,he⟩ := h
  have hp : C c * split u = C (w^l) * split (fun i ↦ (v i-τ)/w) := by
    apply Polynomial.funext
    intro z
    simp only [eval_mul,eval_C]
    rw [← shift_eval _ _ _ _ hw,he]
  have hh := congrArg leadingCoeff hp
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    (split_monic _).leadingCoeff,(split_monic _).leadingCoeff,mul_one,mul_one] at hh
  rw [← hh] at hp
  exact ⟨τ,w,hw,mul_left_cancel₀ (C_ne_zero.mpr hc) hp⟩

theorem affine_split_length (h : Affine (split u) (split v)) : r = l := by
  obtain ⟨_,_,_,he⟩ := affine_split_necessary h
  simpa only [split_degree] using congrArg natDegree he

theorem affine_split {u v : Vec r} :
    Affine (split u) (split v) ↔
      ∃ (τ w : ℂ) (σ : Equiv.Perm (Fin r)), w ≠ 0 ∧ ∀ i, v (σ i) = τ+w*u i := by
  constructor
  · intro h
    obtain ⟨τ,w,hw,hp⟩ := affine_split_necessary h
    obtain ⟨σ,hσ⟩ := split_eq hp
    refine ⟨τ,w,σ,hw,fun i ↦ ?_⟩
    rw [hσ,Function.comp_apply,mul_div_cancel₀ _ hw]
    ring
  rintro ⟨τ,w,σ,hw,hσ⟩
  refine ⟨τ,w,w^r,hw,pow_ne_zero _ hw,fun z ↦ ?_⟩
  rw [← split_perm v σ,shift_eval _ _ _ _ hw]
  have he : (fun i ↦ ((v ∘ σ) i-τ)/w) = u := by
    ext i
    rw [Function.comp_apply,hσ,add_sub_cancel_left,mul_div_cancel_left₀ _ hw]
  rw [he]

end FiniteHilbert.LongScalar
