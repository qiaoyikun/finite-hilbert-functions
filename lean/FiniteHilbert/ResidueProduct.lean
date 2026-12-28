import FiniteHilbert.ResidueTail
import FiniteHilbert.IdealProducts

/-! The same residue functional gives every product on the graded tail. -/

noncomputable section
open IsLocalRing
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R] {x : R} {d i : ℕ}

namespace Generator

variable (h : Generator x d)
include h

theorem decompose : maximalIdeal R = Ideal.span {x} ⊔ transverse x d := by
  apply le_antisymm _ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) inf_le_left)
  intro a ha
  let y : maximalIdeal R := ⟨a,ha⟩
  exact Submodule.mem_sup.mpr ⟨h.lift y*x,Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩,
    _,h.difference y,add_sub_cancel _ _⟩

theorem kills {u y : R} (hu : u ∈ transverse x d) (hy : y ∈ maximalIdeal R ^ d) :
    u*y = 0 := by
  rw [h.powers d le_rfl] at hy
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hx := (transverse_iff.mp hu).2
  have he : x^d = x^(d-1)*x := by rw [← pow_succ,Nat.sub_add_cancel h.pos]
  rw [he]
  linear_combination x*b*hx

theorem annihilate : transverse x d * maximalIdeal R ^ d = ⊥ :=
  eq_bot_iff.mpr <| Ideal.mul_le.mpr fun _ hu _ hy ↦ Ideal.mem_bot.mpr (h.kills hu hy)

/-- Any nonzero later power contains all the mixed products at the
initial degree. In particular they lie in the final nonzero power
when the maximal ideal is nilpotent. -/
theorem mixed_le (hn : maximalIdeal R ^ i ≠ ⊥) :
    transverse x d * maximalIdeal R ^ (d-1) ≤ maximalIdeal R ^ i := by
  apply Ideal.mul_le.mpr
  intro u hu z hz
  have ht (v : R) (hv : v ∈ maximalIdeal R) : v*z ∈ maximalIdeal R ^ d := by
    have := Ideal.mul_mem_mul hv hz
    rwa [← pow_succ',Nat.sub_add_cancel h.pos] at this
  have hk : x*(u*z) = 0 := by rw [mul_left_comm]; exact h.kills hu (ht x h.mem)
  have step (j : ℕ) (hij : j ≤ i) (hj : d ≤ j) : u*z ∈ maximalIdeal R ^ j := by
    induction j, hj using Nat.le_induction with
    | base => exact ht _ (transverse_iff.mp hu).1
    | succ j hj ih =>
      have he := ih (by omega)
      rw [h.powers _ hj] at he
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp he
      have hne : maximalIdeal R ^ (j+1) ≠ ⊥ := fun e ↦
        hn (eq_bot_iff.mpr ((Ideal.pow_le_pow_right hij).trans e.le))
      have hm : a ∈ maximalIdeal R := by
        by_contra h'
        apply h.power_ne (by omega) hne
        apply (notMem_maximalIdeal.mp h').mul_right_eq_zero.mp
        rw [pow_succ',mul_left_comm,ha,hk]
      rw [← ha,pow_succ']
      exact Ideal.mul_mem_mul hm (Ideal.pow_mem_pow h.mem _)
  rcases le_total d i with hdi|hid
  · exact step _ le_rfl hdi
  exact Ideal.pow_le_pow_right hid (ht _ (transverse_iff.mp hu).1)

theorem product_error (f : Fin i → maximalIdeal R) :
    (∏ j, (f j).val) - (∏ j, h.lift (f j)) * x^i ∈
      transverse x d * maximalIdeal R ^ (i-1) := by
  have he := ScalarTail.product_difference Finset.univ
    (fun j ↦ (f j).property) (fun j ↦ Ideal.mul_mem_left _ (h.lift (f j)) h.mem)
    (fun j ↦ h.difference (f j))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using he

/-- With lifts satisfying the defining equations, the formula above the
starting degree is exact in the ring itself. -/
theorem product_exact (hi : d < i) (f : Fin i → maximalIdeal R) :
    (∏ j, (f j).val) = (∏ j, h.lift (f j)) * x^i := by
  apply sub_eq_zero.mp
  apply Ideal.mem_bot.mp
  rw [← h.annihilate]
  exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (show d ≤ i-1 by omega)) (h.product_error f)

/-- Every nonzero power from d onwards has a one-dimensional quotient
over the residue field. A coefficient is unique modulo the maximal ideal. -/
theorem coefficient_zero (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥) (a : R) :
    a*x^i ∈ maximalIdeal R ^ (i+1) ↔ residue R a = 0 := by
  rw [pow_succ',h.powers i hi,Ideal.mem_mul_span_singleton,residue_eq_zero_iff]
  constructor
  · rintro ⟨b,hb,he⟩
    by_contra ha
    have hh : IsUnit (a-b) := notMem_maximalIdeal.mp fun hh ↦
      ha (by simpa using add_mem hh hb)
    apply h.power_ne hi hn
    apply hh.mul_right_eq_zero.mp
    rw [sub_mul,he,sub_self]
  exact fun ha ↦ ⟨a,ha,rfl⟩

theorem mixed_at (hi : d ≤ i) (hnext : maximalIdeal R ^ (d+1) ≠ ⊥) :
    transverse x d * maximalIdeal R ^ (i-1) ≤ maximalIdeal R ^ (i+1) := by
  rcases hi.eq_or_lt with rfl|hlt
  · exact h.mixed_le hnext
  exact (Ideal.mul_mono_right (Ideal.pow_le_pow_right (show d ≤ i-1 by omega))).trans
    (h.annihilate.le.trans bot_le)

/-- No nonvanishing assumption on the target piece is needed in this direction. -/
theorem product_mod (hi : d ≤ i) (hnext : maximalIdeal R ^ (d+1) ≠ ⊥)
    (f : Fin i → maximalIdeal R) {a : R}
    (ha : (∏ j, h.functional (f j)) = residue R a) :
    (∏ j, (f j).val) - a*x^i ∈ maximalIdeal R ^ (i+1) := by
  let b := ∏ j, h.lift (f j)
  have hb : residue R b = residue R a := (map_prod (residue R) _ _).trans ha
  have hm : b-a ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_sub,hb,sub_self]
  have he := Ideal.mul_mem_mul hm (Ideal.pow_mem_pow h.mem i)
  rw [← pow_succ',sub_mul] at he
  exact sub_add_sub_cancel (∏ j, (f j).val) (b * x^i) (a * x^i) ▸
    add_mem (h.mixed_at hi hnext (h.product_error f)) he

theorem product_iff (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥)
    (hnext : maximalIdeal R ^ (d+1) ≠ ⊥)
    (f : Fin i → maximalIdeal R) (a : R) :
    (∏ j, (f j).val) - a*x^i ∈ maximalIdeal R ^ (i+1) ↔
      (∏ j, h.functional (f j)) = residue R a := by
  refine ⟨fun he ↦ ?_,h.product_mod hi hnext f⟩
  let b := ∏ j, h.lift (f j)
  have hb : (∏ j, h.functional (f j)) = residue R b := (map_prod (residue R) _ _).symm
  have hdiff := h.mixed_at hi hnext (h.product_error f)
  rw [hb,← sub_eq_zero,← map_sub,← h.coefficient_zero hi hn,sub_mul]
  simpa only [sub_sub_sub_cancel_left] using sub_mem he hdiff

end Generator
end FiniteHilbert.PrincipalLayer
