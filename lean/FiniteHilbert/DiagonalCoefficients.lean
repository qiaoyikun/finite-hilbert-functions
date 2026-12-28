import FiniteHilbert.DiagonalSamples

/-!
# Explicit diagonal coefficients

The first r columns are the coordinate columns. In each remaining
column every entry is 1 except the first, which distinguishes these
columns. Thus any two columns are independent when r ≥ 2.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable {n : ℕ} (hr : 2 ≤ r) (hn : r < n)


def coefficient (a : Fin r) (j : Fin n) : ℂ :=
  if j.val < r then if j.val = a.val then 1 else 0
  else if a.val = 0 then (j.val : ℂ) + 1 else 1

def code (r n : ℕ) : Vec r →ₗ[ℂ] Vec n where
  toFun c j := ∑ a, c a * coefficient a j
  map_add' c d := by
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' t c := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem code_axis (a : Fin r) (j : Fin n) :
    code r n (basisVector a) j = coefficient a j := by
  change ∑ b, basisVector a b * coefficient b j = _
  simp [axis_delta,ite_mul]

theorem code_front (h : r ≤ n) (c : Vec r) (a : Fin r) : code r n c (a.castLE h) = c a := by
  change ∑ b, c b * coefficient b (a.castLE h) = _
  simp [coefficient,a.isLt,← Fin.ext_iff,mul_ite]

theorem code_inj (h : r ≤ n) : Function.Injective (code r n) := by
  intro c d ht
  funext a
  rw [← code_front h c a,ht,code_front]

theorem front_value (h : r ≤ n) (a b : Fin r) :
    coefficient a (b.castLE h) = basisVector a b :=
  (code_axis _ _).symm.trans (code_front h _ b)

theorem back_ne (a : Fin r) {j : Fin n} (hj : r ≤ j.val) : coefficient a j ≠ 0 := by
  simp only [coefficient,if_neg (not_lt.mpr hj)]
  split
  · exact_mod_cast Nat.succ_ne_zero j.val
  exact one_ne_zero

theorem separate_columns (hr : 2 ≤ r) {i j : Fin n} (hij : i ≠ j) {x y : ℂ}
    (he : ∀ a : Fin r, coefficient a i * x + coefficient a j * y = 0) :
    x = 0 := by
  haveI : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  by_cases hi : i.val < r
  · let a : Fin r := ⟨i.val,hi⟩
    have hai : coefficient a i = 1 := by simp [coefficient,a,hi]
    by_cases hj : j.val < r
    · have haj : coefficient a j = 0 := by
        simp [coefficient,a,hj,Ne.symm (mt Fin.ext hij)]
      simpa [hai,haj] using he a
    obtain ⟨b,hb⟩ := exists_ne a
    have hbi : coefficient b i = 0 := by
      have hv : i.val ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
      simp [coefficient,hi,hv]
    have hy := he b
    rw [hbi,zero_mul,zero_add] at hy
    have hy' := (mul_eq_zero.mp hy).resolve_left (back_ne b (le_of_not_gt hj))
    simpa [hai,hy'] using he a
  by_cases hj : j.val < r
  · obtain ⟨b,hb⟩ := exists_ne (⟨j.val,hj⟩ : Fin r)
    have hv : j.val ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
    have hbj : coefficient b j = 0 := by simp [coefficient,hj,hv]
    have hx := he b
    rw [hbj,zero_mul,add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left (back_ne b (le_of_not_gt hi))
  have h₀ := he ⟨0,by omega⟩
  have h₁ := he ⟨1,by omega⟩
  simp [coefficient,hi,hj] at h₀ h₁
  have hz : ((i.val : ℂ) - j.val) * x = 0 := by
    linear_combination h₀ - (j.val + 1 : ℂ) * h₁
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (Nat.cast_injective.ne (mt Fin.ext hij)))

end FiniteHilbert.Terminal
