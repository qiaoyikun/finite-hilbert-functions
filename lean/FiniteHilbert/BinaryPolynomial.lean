import FiniteHilbert.ProductForms

/-!
# Dehomogenization of a binary form
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open Polynomial

abbrev two (L : HF) : HF := 1 :: 2 :: L
abbrev deg (L : HF) := lastDegree (two L)
abbrev Form (L : HF) := ↥(W (two L))

variable {L : HF}

def dehom (L : HF) : Form L →ₗ[ℂ] ℂ[X] :=
  (MvPolynomial.aeval (R := ℂ) ![Polynomial.X,(1 : ℂ[X])]).toLinearMap.comp
    ((Forms (two L)).subtype.comp (homogeneousEquiv (two L)).symm.toLinearMap)

def coefficient (L : HF) (i : ℕ) : Module.Dual ℂ (Form L) :=
  (lcoeff ℂ i).comp (dehom L)

theorem dot_two (x y : Vec 2) : SymSq.dual _ x y = x 0 * y 0 + x 1 * y 1 := by
  simpa [linearForm,Fin.sum_univ_two] using (eval_linear x y).symm

theorem dehom_product (x : Fin (deg L) → Vec 2) :
    dehom L (Terminal.product (two L) x) = ∏ i, (C (x i 0) * Polynomial.X + C (x i 1)) := by
  change MvPolynomial.aeval (R := ℂ) ![Polynomial.X,(1 : ℂ[X])]
    ((homogeneousEquiv (two L)).symm (Terminal.product (two L) x)).val = _
  unfold Terminal.product
  rw [LinearEquiv.symm_apply_apply]
  change MvPolynomial.aeval (R := ℂ) ![Polynomial.X,(1 : ℂ[X])] (∏ i, linearForm (x i)) = _
  simp [map_prod,linearForm,Fin.sum_univ_two,Algebra.smul_def]

theorem dehom_pure (x : Vec 2) :
    dehom L (purePower (two L) x) = (C (x 0) * Polynomial.X + C (x 1)) ^ deg L := by
  have e : purePower (two L) x = Terminal.product (two L) (fun _ ↦ x) := by
    apply sample_separates
    intro y
    simp [sample_product,sample_power]
  rw [e,dehom_product]
  simp

theorem linear_le (x : Vec 2) : (C (x 0) * Polynomial.X + C (x 1)).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (by simp)) (by simp)


theorem dehom_le (w : Form L) : (dehom L w).natDegree ≤ deg L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e : coefficient L i = 0 := by
    apply power_ext
    intro x
    change (dehom L (purePower _ x)).coeff i = 0
    rw [dehom_pure]
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_pow_le.trans ?_) hi
    simpa only [mul_one] using Nat.mul_le_mul_left (deg L) (linear_le x)
  exact DFunLike.congr_fun e w

theorem highest (w : Form L) :
    coefficient L (deg L) w = sample (H := two L) ![1,0] w := by
  have e : coefficient L (deg L) = sample (H := two L) ![1,0] := by
    apply power_ext
    intro x
    change (dehom L (purePower _ x)).coeff _ = _
    rw [dehom_pure,sample_power]
    have h := coeff_pow_of_natDegree_le (m := deg L) (linear_le x)
    rw [mul_one] at h
    rw [h]
    change _ = SymSq.dual 2 x ![1,0] ^ deg L
    simp [dot_two,coeff_C_mul_X]
  exact DFunLike.congr_fun e w

theorem sample_scale (w : Form L) (c : ℂ) (x : Vec 2) :
    sample (H := two L) (c • x) w = c ^ deg L * sample (H := two L) x w := by
  have e : sample (H := two L) (c • x) = c ^ deg L • sample (H := two L) x := by
    apply power_ext
    intro y
    simp only [sample_power,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_pow,deg]
  exact DFunLike.congr_fun e w

theorem affine_eval (w : Form L) (a : ℂ) :
    Polynomial.aeval a (dehom L w) = sample (H := two L) ![a,1] w := by
  have e : (Polynomial.aeval a).toLinearMap.comp (dehom L) = sample (H := two L) ![a,1] := by
    apply power_ext
    intro x
    change Polynomial.aeval a (dehom L (purePower _ x)) = _
    rw [dehom_pure,sample_power]
    change _ = SymSq.dual 2 x ![a,1] ^ deg L
    simp [dot_two]
  exact DFunLike.congr_fun e w

theorem dehom_injective (L : HF) : Function.Injective (dehom L) := by
  intro w z he
  apply sample_separates
  intro x
  change Vec 2 at x
  by_cases h : x 1 = 0
  · have hx : x = x 0 • ![1,0] := by
      ext i
      fin_cases i <;> simp [h]
    have eq : coefficient L (deg L) w = coefficient L (deg L) z :=
      congrArg (lcoeff ℂ (deg L)) he
    rw [hx,sample_scale,sample_scale,← highest,← highest,eq]
  have hx : x = x 1 • ![x 0 / x 1,1] := by
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ h]
  rw [hx,sample_scale,sample_scale,← affine_eval,← affine_eval,he]

end FiniteHilbert.BinaryForms
