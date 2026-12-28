import FiniteHilbert.LongScalarTangent

/-! Lifting a prescribed triangular tangent map to adapted generators. -/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

theorem scaled_gen (g : Gen A x y) {a : ℂ} (ha : a ≠ 0) : Gen A x (a • y) := by
  rw [Algebra.smul_def]
  exact g.scale (IsUnit.map _ (isUnit_iff_ne_zero.mpr ha))

theorem upper_gen (g : Gen A x y) {a : ℂ} (ha : a ≠ 0) (τ : ℂ) :
    Gen A (a • x + (a*τ) • y) y := by
  have hg : Gen A y (x+τ • y) := by
    simpa only [neg_mul,sub_neg_eq_add,Algebra.smul_def] using
      g.swap.shear (-(algebraMap ℂ A.carrier τ))
  rw [← smul_smul,← smul_add]
  exact (scaled_gen hg ha).swap

theorem correct (hd : 2 ≤ d) (hl : d < e) (g : Gen A X y) (h : Chain A X d e)
    (hb : X^(d-1)*y ∈ maximal A^e) :
    ∃ Y, Adapted A X Y d e ∧ Y-y ∈ maximal A^2 := by
  obtain ⟨b,hb⟩ := h.last_line hb
  refine ⟨y-b • X^(e-d+1),⟨?_,h,?_⟩,?_⟩
  · rw [Algebra.smul_def,pow_succ,← mul_assoc]
    exact g.shear _
  · rw [mul_sub,hb,mul_smul_comm,← pow_add,show d-1+(e-d+1)=e by omega,sub_self]
  rw [sub_right_comm,sub_self,zero_sub,Algebra.smul_def]
  exact (maximal A^2).neg_mem (Ideal.mul_mem_left _ _
    (Ideal.pow_le_pow_right (by omega : 2 ≤ e-d+1) (Ideal.pow_mem_pow g.left _)))


theorem lift_change (hd : 2 ≤ d) (hl : d < e) (ha : HasHilbert A (hilbert d e))
    (ht : Presented A x y e d (rows t)) {a w : ℂ} (hna : a ≠ 0) (hnw : w ≠ 0) (τ : ℂ) :
    ∃ X Y, Adapted A X Y d e ∧ X-(a • x+(a*τ) • y) ∈ maximal A^2 ∧
      Y-(a*w) • y ∈ maximal A^2 ∧ X^e = a^e • x^e := by
  let X := a • x + (a*τ) • y
  have g : Gen A X y := upper_gen ht.gen hna τ
  have h := adapted_of_presented hd hl ha ht
  have hu : X-(a • x+(a*τ) • y) ∈ maximal A^2 := by rw [sub_self]; exact zero_mem _
  have hw := top_change hd hl ht g.left hu
  have hx : X^e ≠ 0 := by rw [hw]; exact smul_ne_zero (pow_ne_zero e hna) h.chain.nonzero
  obtain ⟨hm,hn⟩ := ends hl.le ha
  have hX := chain_of_power (by omega) hl.le (rank_d hl.le ha) hm hn g.left
    (lower_nonzero g.left hx hn hl.le)
  have hb : X^(d-1)*((a*w) • y) ∈ maximal A^e := by
    rw [mul_comm,smul_mul_assoc,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h.chain.mixed h.trans (Ideal.pow_mem_pow g.left _))
  obtain ⟨Y,hY,hv⟩ := correct hd hl (scaled_gen g (mul_ne_zero hna hnw)) hX hb
  exact ⟨X,Y,hY,hu,hv,hw⟩

end FiniteHilbert.LongScalar
