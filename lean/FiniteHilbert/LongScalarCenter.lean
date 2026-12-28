import FiniteHilbert.LongScalarConjugation
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! The barycentre removes translation, also for lists with repeated roots. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}


theorem centered (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2) (u : Vec r) :
    ∃ v : Vec r, ∑ i, v i = 0 ∧ algebra hd hl.le u = algebra hd hl.le v := by
  let t := (∑ i, u i) / (r : ℂ)
  refine ⟨fun i ↦ u i - t,?_,(algebra_eq hd hl hr).mpr
    ⟨-t,1,Equiv.refl _,one_ne_zero,fun i ↦ by simp [sub_eq_add_neg,add_comm]⟩⟩
  by_cases h : r = 0
  · subst r
    simp
  have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h
  simp [Finset.sum_sub_distrib,t,mul_div_cancel₀ _ hn]

theorem no_translation (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (s : Equiv.Perm (Fin r)) {t w : ℂ} (h : ∀ i, v (s i) = t + w*u i) :
    v ∘ s = fun i ↦ w*u i := by
  funext i
  have hsum := Equiv.sum_comp s v
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,hu,hv,mul_zero,add_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have ht := (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)))
  simp [h,ht]

theorem split_scale (u : Vec r) {w : ℂ} (hw : w ≠ 0) :
    split (fun i ↦ w*u i) = (split u).scaleRoots w := by
  apply Polynomial.funext
  intro z
  obtain ⟨b,rfl⟩ := mul_left_surjective₀ hw z
  have hh := scaleRoots_eval₂_mul (p := split u) (RingHom.id _) b w
  change eval (w*b) _ = w^_ * eval b _ at hh
  rw [hh,split_degree,split_eval,split_eval,show w^r = ∏ _ : Fin r, w by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

end FiniteHilbert.LongScalar
