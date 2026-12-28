import FiniteHilbert.DenseCenter
import FiniteHilbert.LongScalarCenter

/-! Recovering the barycentre and the centered root list from ordinary coefficients. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}


theorem split_shift (u : Vec r) (t : ℂ) :
    (split u).comp (X+C t) = split (fun i ↦ u i - t) := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,eval_add,eval_X,eval_C,split_eval,split_eval]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

theorem split_mean (h : Reads φ n a p) (hr : r = p.natDegree)
    (hz : p ≠ 0) (hp : p = C p.leadingCoeff * split u) :
    ∑ i, (u i - φ (translation r a)) = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl|hpos
  · simp
  have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hc := leadingCoeff_ne_zero.mpr hz
  have hv : (split u).coeff (r-1) = -∑ i, u i := by
    simpa [split] using prod_X_sub_C_coeff_card_pred Finset.univ u (by simpa using hpos)
  have he := congrArg (fun f : ℂ[X] ↦ f.coeff (r-1)) hp
  simp only [coeff_C_mul,hv] at he
  have hle : r ≤ n := hr.symm ▸ h.bound
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [translation,map_div₀,map_neg,map_mul,map_natCast,h.coeff _ (by omega),h.coeff _ hle,he]
  rw [show p.coeff r = p.leadingCoeff by rw [hr,leadingCoeff]]
  field_simp
  ring


theorem centered_data (h : Reads φ n a p) (hz : p ≠ 0) (hr : r = p.natDegree) :
    ∃ u : Vec r, (∑ i, u i) = 0 ∧ Affine p (split u) ∧
      ∀ i, φ (centeredCoeff r a i) = (split u).coeff (r-i) := by
  subst r
  obtain ⟨u,hp⟩ := factorize hz
  let t := φ (translation p.natDegree a)
  let v : Vec p.natDegree := fun i ↦ u i - t
  have hc := leadingCoeff_ne_zero.mpr hz
  have he : p.comp (X+C t) = C p.leadingCoeff * split v := by
    calc
      _ = (C p.leadingCoeff * split u).comp (X+C t) := congrArg (fun q : ℂ[X] ↦ q.comp (X+C t)) hp
      _ = _ := by rw [mul_comp,C_comp,split_shift]
  refine ⟨v,split_mean h rfl hz hp,⟨-t,1,p.leadingCoeff⁻¹,one_ne_zero,inv_ne_zero hc,?_⟩,?_⟩
  · intro z
    have hez := congrArg (eval (-t + 1*z)) he
    simp only [eval_comp,eval_add,eval_X,eval_C,eval_mul,one_mul,neg_add_cancel_comm] at hez
    rw [one_mul,hez,inv_mul_cancel_left₀ hc]
  intro i
  rw [h.centered rfl]
  change (p.comp (X+C t)).coeff _ / _ = _
  rw [he,coeff_C_mul,mul_div_cancel_left₀ _ hc]

end FiniteHilbert.LongScalar
