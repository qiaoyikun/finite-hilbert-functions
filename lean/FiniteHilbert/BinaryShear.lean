import FiniteHilbert.StringNormal
import HilbertModality.BinaryEndpoint

/-!
# Shearing a binary presentation

If k ≥ 3, changing the transverse generator x to x + t y leaves
the normal exponent of y² = x^k unchanged. This follows by completing
a second square and extracting a unit root in the finite local algebra.
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace FiniteHilbert.Binary

variable {A : LocalModel} {x y t : A.carrier} {k e : ℕ}

theorem taylor (hx : x ∈ maximal A) (hy : y ∈ maximal A) (t : A.carrier) (n : ℕ) :
    ∃ u ∈ maximal A^n,
      (x+t*y)^(n+2) = x^(n+2) + (↑(n+2 : ℕ) : A.carrier)*t*x^(n+1)*y + u*y^2 := by
  induction n with
  | zero =>
    refine ⟨t^2,by simp,?_⟩
    push_cast
    ring
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u*(x+t*y) + (↑(n+2 : ℕ) : A.carrier)*t^2*x^(n+1),
      Submodule.add_mem _ (Ideal.mul_mem_mul hu
        ((maximal A).add_mem hx (Ideal.mul_mem_left _ _ hy)))
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx _)),?_⟩
    rw [pow_succ (x+t*y) (n+2),he]
    push_cast
    ring

theorem scale_square (hn : maximal A^(e+1) = ⊥) (g : Gen A x y)
    {w : A.carrier} (hw : IsUnit w) (he : y^2 = w*x^k) :
    ∃ z, Gen A x z ∧ z^2 = x^k := by
  obtain ⟨d,hd⟩ := hw.exists_right_inv
  obtain ⟨r,hr,hr'⟩ := unit_root hn (isUnit_of_mul_eq_one d w (by rw [mul_comm,hd]))
  exact ⟨_,g.scale hr,by rw [mul_pow, hr', he, ← mul_assoc, mul_comm d w, hd, one_mul]⟩

theorem shear_square_aux (hn : maximal A^(e+1) = ⊥) (g : Gen A x y)
    (hk : 3 ≤ k) (he : y^2 = (x+t*y)^k) : ∃ z, Gen A x z ∧ z^2 = x^k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  obtain ⟨u,hu,hp⟩ := taylor g.left g.right t n
  have h1 : IsUnit (1-u) := by
    apply unit_of_close (A := A) isUnit_one
    rw [sub_sub_cancel]
    exact Ideal.pow_le_self (by omega : n ≠ 0) hu
  obtain ⟨w,hw⟩ := h1.exists_right_inv
  have hw' : IsUnit w := isUnit_of_mul_eq_one w (1-u) (by rw [mul_comm,hw])
  obtain ⟨v,hv⟩ := (unit_two A).exists_right_inv
  let c := (↑(n+2 : ℕ) : A.carrier)*t
  let b := w*c*v
  have hb : 2*b = w*c := by unfold b; linear_combination w*c*hv
  have h2 : (1-u)*y^2 = x^(n+2) + c*x^(n+1)*y := by
    unfold c
    linear_combination he + hp
  have h3 : y^2 = w*x^(n+2) + (2*b)*x^(n+1)*y := by
    rw [hb]
    linear_combination w*h2 - y^2*hw
  have hw'' : IsUnit (w+b^2*x^n) := by
    apply unit_of_close (A := A) hw'
    rw [sub_add_cancel_left]
    exact (maximal A).neg_mem (Ideal.mul_mem_left _ _
      (Ideal.pow_le_self (by omega : n ≠ 0) (Ideal.pow_mem_pow g.left _)))
  apply scale_square hn (g.shear (b*x^n)) hw''
  linear_combination h3

theorem shear_square (hn : maximal A^(e+1) = ⊥) (g : Gen A x y)
    (hk : 3 ≤ k) (he : y^2 = x^k) (t : A.carrier) :
    ∃ z, Gen A (x+t*y) z ∧ z^2 = (x+t*y)^k := by
  have g' : Gen A (x+t*y) y := by simpa using (g.swap.shear (-t)).swap
  apply shear_square_aux (t := -t) hn g' hk
  rwa [show x+t*y + -t*y = x by ring]

theorem top_shear (hn : maximal A^(e+1) = ⊥) (g : Gen A x y) (hd : 2 ≤ e)
    (hy : y^2 ∈ maximal A^3) (t : A.carrier) :
    (x+t*y)^e = x^e + (e : A.carrier)*t*x^(e-1)*y := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨u,hu,hp⟩ := taylor g.left g.right t n
  have hz : u*y^2 ∈ maximal A^(n+3) := by rw [pow_add]; exact Ideal.mul_mem_mul hu hy
  rw [hn,Ideal.mem_bot] at hz
  rw [hp, hz, add_zero]; rfl

/-- If the last mixed word is a nonzero multiple of the last pure
power, make that pure power zero. -/
theorem cancel_top (hn : maximal A^(e+1) = ⊥) (g : Gen A x y)
    (hd : 2 ≤ e) (hk : 3 ≤ k) (he : y^2 = x^k)
    {c : A.carrier} (hc : IsUnit c) (hm : x^(e-1)*y = c*x^e) :
    ∃ X Y, Gen A X Y ∧ X^e = 0 ∧ Y^2 = X^k := by
  have hu : IsUnit (e : A.carrier) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : e ≠ 0) : (e:ℂ) ≠ 0)).map
        (algebraMap ℂ A.carrier)
  obtain ⟨t,ht⟩ := (hu.mul hc).exists_right_inv
  obtain ⟨z,hz,hz'⟩ := shear_square hn g hk he (-t)
  refine ⟨_,z,hz,?_,hz'⟩
  have hh : y^2 ∈ maximal A^3 := he.symm ▸ Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow g.left _)
  rw [top_shear hn g hd hh, mul_assoc _ (x^(e-1)) y, hm]
  linear_combination -x^e*ht

theorem branch_power (h : x*y = 0) (hd : 1 ≤ e) :
    (x+y)^e = x^e+y^e := by
  induction e,hd using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hxy : x^i*y = 0 := by
      rw [← Nat.sub_add_cancel hi, pow_succ, mul_assoc, h, mul_zero]
    have hyx : y^i*x = 0 := by
      rw [← Nat.sub_add_cancel hi, pow_succ, mul_assoc, mul_comm y x, h, mul_zero]
    rw [pow_succ, ih, add_mul, mul_add, mul_add, hxy, hyx, zero_add, add_zero, pow_succ, pow_succ]

theorem split_power (he : y^2 = x^2) (n : ℕ) :
    (x+y)^(n+1) = (2 : A.carrier)^n*(x^(n+1)+x^n*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+y) (n+1), ih]
    linear_combination 2^n*x^n*he

theorem split_cancel (g : Gen A x y) (he : y^2 = x^2)
    {c : ℂ} (hc : c ≠ 1) (hc' : c ≠ -1)
    (hm : x^e*y = c • x^(e+1)) :
    ∃ X Y, Gen A X Y ∧ X^(e+1) = 0 ∧ Y^2 = X^2 := by
  let s := -(1+c)/(1-c)
  have h₀ : 1+c ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hc'
  have h₁ : 1-c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₀) h₁
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq s (Nat.succ_pos e)
  have ht' : t ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero e)] at ht
    exact hs ht.symm
  let φ := algebraMap ℂ A.carrier
  have hp := (g.pair.scale ((isUnit_iff_ne_zero.mpr ht').map φ)).pair
  have hw : (x+y)*(φ t*(x-y)) = 0 := by
    rw [mul_left_comm,show (x+y)*(x-y) = 0 by linear_combination -he,mul_zero]
  refine ⟨_,_,hp,?_,by linear_combination -4*hw⟩
  rw [branch_power hw (Nat.succ_pos _), mul_pow, ← map_pow, ht,
    split_power (A := A) he, sub_eq_add_neg, split_power (A := A) (y := -y) (by simpa)]
  have hs' : 1+c+s*(1-c) = 0 := by
    unfold s
    rw [div_mul_cancel₀ _ h₁,add_neg_cancel]
  have hv := congrArg φ hs'
  simp only [map_add,map_sub,map_mul,map_one,map_zero] at hv
  rw [mul_neg,hm,Algebra.smul_def]
  change _ + φ s * _ = _
  linear_combination 2^e*x^(e+1)*hv

end FiniteHilbert.Binary
