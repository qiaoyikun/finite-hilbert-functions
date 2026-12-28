import FiniteHilbert.ScalarFamily

/-! The length of the scalar tail changes the group acting on the binary cubic. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module Filter
namespace FiniteHilbert.ScalarTail.Three

variable {s e : ℕ} {A : LocalModel} {a b c : ℂ}

def rep : ℕ → Fin 3 → Coeff
  | 0 => ![cubic 0 0 0, cubic 1 0 0, cubic 0 1 0]
  | _+1 => ![cubic 0 0 0, cubic 0 1 0, cubic 0 0 1]

abbrev BasisAt (s : ℕ) := Frame (s+3) 3 (radicalDim (Cubic.F s))
def table (B : BasisAt s) (i : Fin 3) := law B (rep s i)

section Long

private theorem tidy (w : Form A e 3 (cubic a b c)) (hd : 4 ≤ e) :
    Form A e 3 (cubic 0 b c) := by
  have hn := w.nil
  obtain ⟨x,y,h,h1,h2,h3⟩ := (cubic_iff hn).mp w
  rw [Algebra.smul_def] at h1
  let t := algebraMap ℂ A.carrier a*x^(e-4)
  have ht : t*x^4 = algebraMap ℂ A.carrier a*x^e := by
    unfold t
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd]
  have hx : x^e*x = 0 := by rw [← pow_succ]; exact (h.vanish hn).1
  have ht' : t*x^5 = 0 := by rw [pow_succ,← mul_assoc,ht,mul_assoc,hx,mul_zero]
  have hx' : x^3*y = 0 := by rw [pow_succ,mul_right_comm,h1,mul_assoc,hx,mul_zero]
  have hy' : x^2*y^2 = 0 := by
    rw [pow_succ x 1,pow_one,mul_right_comm,h2,smul_mul_assoc,hx,smul_zero]
  refine (cubic_iff hn).mpr ⟨_,_,h.shear (t*x),?_,?_,?_⟩
  · rw [zero_smul]
    linear_combination h1 - ht
  · linear_combination h2 - 2*t*hx' + t*ht'
  · linear_combination h3 - 3*t*hy' + 3*t^2*x*hx' - t^2*x*ht'

theorem move (w : Form A e 3 (cubic a b c)) (hd : 4 ≤ e) (u : ℂ) :
    Form A e 3 (cubic 0 (b+u*c) c) := by
  have hn := w.nil
  obtain ⟨x,y,w⟩ := w
  have h := w.gen
  have h1 : x^2*y = a • x^e := by simpa [cubic] using w.top 2 1 (by decide) rfl
  have h2 : x*y^2 = b • x^e := by simpa [cubic] using w.top 1 2 (by decide) rfl
  have h3 : y^3 = c • x^e := by simpa [cubic] using w.top 0 3 (by decide) rfl
  let φ := algebraMap ℂ A.carrier
  let t := φ u
  have hg : Gen A (x+t*y) y := by simpa using (h.swap.shear (-t)).swap
  have hv' (p q : ℕ) (hq : 0 < q) (hp : 3 < p+q) : x^p*y^q = 0 :=
    w.vanish (by decide) hq hp
  have heq (n) (hi : 4 ≤ n) : (x+t*y)^n = x^n := by
    induction n,hi using Nat.le_induction with
    | base =>
      linear_combination 4*t*hv' 3 1 (by decide) (by decide) +
        6*t^2*hv' 2 2 (by decide) (by decide) + 4*t^3*hv' 1 3 (by decide) (by decide) +
        t^4*hv' 0 4 (by decide) (by decide)
    | succ i hi ih =>
      have hy := hv' i 1 (by decide) (by omega)
      rw [pow_one] at hy
      rw [pow_succ,ih,mul_add,← pow_succ,mul_left_comm,hy,mul_zero,add_zero]
  apply tidy (a := a+2*u*b+u^2*c) _ hd
  refine (cubic_iff hn).mpr ⟨_,_,hg,?_,?_,by rw [heq e hd,h3]⟩
  · rw [heq e hd]
    simp only [Algebra.smul_def,map_add,map_mul,map_pow,map_ofNat] at h1 h2 h3 ⊢
    unfold t φ
    linear_combination h1 + 2*algebraMap ℂ A.carrier u*h2 + (algebraMap ℂ A.carrier u)^2*h3
  · rw [heq e hd]
    simp only [Algebra.smul_def,map_add,map_mul] at h2 h3 ⊢
    unfold t φ
    linear_combination h2 + algebraMap ℂ A.carrier u*h3

theorem long (w : Form A (s+1+3) 3 (cubic a b c)) :
    Form A (s+1+3) 3 (rep (s+1) (if c ≠ 0 then 2 else if b ≠ 0 then 1 else 0)) := by
  by_cases hc : c ≠ 0
  · rw [if_pos hc]
    have h := move w (by omega) (-b/c)
    rw [div_mul_cancel₀ _ hc,add_neg_cancel] at h
    change Form A _ 3 (cubic 0 0 1)
    apply h.scale (by omega) one_ne_zero hc
    intro q hq hl
    unfold cubic
    split_ifs <;> simp
  rw [if_neg hc]
  replace hc := not_not.mp hc
  subst c
  have h := tidy w (by omega)
  by_cases hb : b ≠ 0
  · rw [if_pos hb]
    change Form A _ 3 (cubic 0 1 0)
    apply h.scale (by omega) one_ne_zero hb
    intro q hq hl
    unfold cubic
    split_ifs <;> simp
  rw [if_neg hb]
  rw [not_not.mp hb] at h
  exact h

end Long


section Short

open Polynomial in
private theorem root (a b c : ℂ) : ∃ t : ℂ, t^3 + 3*a*t^2 + 3*b*t + c = 0 := by
  let p : Polynomial ℂ := Polynomial.X^3 + C (3*a)*Polynomial.X^2 + C (3*b)*Polynomial.X + C c
  have hd : p.degree ≠ 0 := by
    intro h
    have h3 : p.coeff 3 = 0 := coeff_eq_zero_of_degree_lt (by rw [h];norm_num)
    simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h3
    norm_num at h3
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hd
  exact ⟨t,by simpa [IsRoot,p] using ht⟩

theorem zero_direction (w : Form A 3 3 (cubic a b c)) : ∃ a b, Form A 3 3 (cubic a b 0) := by
  have hn := w.nil
  obtain ⟨x,y,h,h1,h2,h3⟩ := (cubic_iff hn).mp w
  obtain ⟨t,ht⟩ := root a b c
  let φ := algebraMap ℂ A.carrier
  have he := congrArg φ ht
  have hg : Gen A x (y+φ t*x) := by simpa using h.shear (-φ t)
  refine ⟨a+t,b+2*t*a+t^2,(cubic_iff hn).mpr ⟨_,_,hg,?_,?_,?_⟩⟩
  all_goals
    unfold φ at *
    simp only [Algebra.smul_def,map_add,map_mul,map_pow,map_ofNat,map_zero] at he h1 h2 h3 ⊢
  · linear_combination h1
  · linear_combination h2 + 2*algebraMap ℂ A.carrier t*h1
  · linear_combination h3 + 3*algebraMap ℂ A.carrier t*h2 +
      3*(algebraMap ℂ A.carrier t)^2*h1 + x^3*he

theorem double (w : Form A 3 3 (cubic a 0 0)) (ha : a ≠ 0) : Form A 3 3 (rep 0 1) := by
  have hn := w.nil
  obtain ⟨x,y,h,h1,h2,h3⟩ := (cubic_iff hn).mp w
  have hu := (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map (algebraMap ℂ A.carrier)
  change Form A 3 3 (cubic 1 0 0)
  refine (cubic_iff hn).mpr ⟨_,_,h.scale hu,?_,?_,?_⟩
  · rw [mul_left_comm,h1,Algebra.smul_def,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,
      map_one,one_mul,one_smul]
  · rw [mul_pow,mul_left_comm,h2,zero_smul,mul_zero]
  · rw [mul_pow,h3,zero_smul,mul_zero]

private theorem pivot (w : Form A 3 3 (cubic a b 0)) (hb : b ≠ 0) :
    Form A 3 3 (rep 0 (if 4*b = 3*a^2 then 1 else 2)) := by
  have hn := w.nil
  obtain ⟨x,y,h,h1,h2,h3⟩ := (cubic_iff hn).mp w
  rw [zero_smul] at h3
  let t := -a/(2*b)
  let φ := algebraMap ℂ A.carrier
  let z := x+φ t*y
  let q := 1+2*t*a+t^2*b
  have ht : a+2*t*b = 0 := by unfold t; field_simp; ring
  have hq : 4*b*q = 4*b-3*a^2 := by unfold q t; field_simp; ring
  have hz : z^3 = q • x^3 := by
    have he := congrArg φ (show 1+3*t*a+3*t^2*b = q by unfold q;linear_combination t*ht)
    unfold z φ at *
    simp only [Algebra.smul_def,map_add,map_mul,map_pow,map_ofNat,map_one] at h1 h2 he ⊢
    linear_combination 3*algebraMap ℂ A.carrier t*h1 +
      3*(algebraMap ℂ A.carrier t)^2*h2 + (algebraMap ℂ A.carrier t)^3*h3 + x^3*he
  by_cases hd : 4*b = 3*a^2
  · rw [if_pos hd]
    have hq0 : q = 0 := (mul_eq_zero.mp (hq.trans (sub_eq_zero.mpr hd))).resolve_left
      (mul_ne_zero (by norm_num) hb)
    have ht0 : t ≠ 0 := by intro h'; simp [q,h'] at hq0
    have hg : Gen A x z := by
      simpa [z,add_comm] using (h.scale ((isUnit_iff_ne_zero.mpr ht0).map φ)).shear (-1)
    apply double (a := 1+t*a)
    · refine (cubic_iff hn).mpr ⟨x,z,hg,?_,?_,by rw [hz,hq0]⟩
      · simp only [Algebra.smul_def,z,φ,map_add,map_mul,map_one] at h1 ⊢
        linear_combination algebraMap ℂ A.carrier t*h1
      · rw [← hq0]
        simp only [Algebra.smul_def,z,φ,q,map_add,map_mul,map_one,map_ofNat,map_pow] at h1 h2 ⊢
        linear_combination 2*algebraMap ℂ A.carrier t*h1 + (algebraMap ℂ A.carrier t)^2*h2
    intro he
    unfold q at hq0
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    linear_combination 3*he + t*ht - 2*hq0
  rw [if_neg hd]
  have hqn : q ≠ 0 := fun h' ↦ hd (sub_eq_zero.mp (by rw [← hq,h',mul_zero]))
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (q/b) (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by intro he; exact div_ne_zero hqn hb (by rw [← hr,he];norm_num)
  have hg : Gen A z y := by simpa [z] using (h.swap.shear (-φ t)).swap
  change Form A 3 3 (cubic 0 1 0)
  refine (cubic_iff hn).mpr ⟨_,_,hg.scale ((isUnit_iff_ne_zero.mpr hr0).map φ),?_,?_,?_⟩
  · rw [zero_smul,mul_left_comm]
    have he := congrArg φ ht
    simp only [Algebra.smul_def,z,φ,map_add,map_mul,map_ofNat,map_zero] at h1 h2 he ⊢
    have he' : z^2*y = 0 := by
      unfold z φ
      linear_combination h1 + 2*algebraMap ℂ A.carrier t*h2 +
        (algebraMap ℂ A.carrier t)^2*h3 + x^3*he
    simpa [z,φ] using congrArg (φ r * ·) he'
  · rw [mul_pow,mul_left_comm,one_smul,hz]
    have he : z*y^2 = b • x^3 := by unfold z;linear_combination h2 + φ t*h3
    rw [he,← map_pow,hr,Algebra.smul_def,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
    exact (Algebra.smul_def q (x^3)).symm
  · rw [mul_pow,h3,zero_smul,mul_zero]

theorem short (w : Form A 3 3 (cubic a b c)) : ∃ i, Form A 3 3 (rep 0 i) := by
  obtain ⟨p,q,w⟩ := zero_direction w
  by_cases hq : q = 0
  · subst q
    by_cases hp : p = 0
    · subst p; exact ⟨0,w⟩
    exact ⟨1,double w hp⟩
  exact ⟨_,pivot w hq⟩

end Short


theorem cover (B : BasisAt s) (β) (h : β ∈ X (Cubic.F s)) :
    ∃ i, β ∈ lawOrbit (table B i) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ h
  obtain ⟨a,b,c,w⟩ := (family3 s).normal ha
  change Form A _ 3 (cubic a b c) at w
  have hu : ∃ i, Form A (s+3) 3 (rep s i) := by
    cases s with
    | zero => exact short w
    | succ s => exact ⟨_,long w⟩
  obtain ⟨i,x,y,w⟩ := hu
  exact ⟨_,(isomorphic_iff_lawOrbit (w.models B ha (by decide) (by omega)) hm).mp
    ⟨AlgEquiv.refl⟩⟩

open ScalarCurve in
theorem edges (B : BasisAt s) :
    Degenerates (table B 2) (table B 1) ∧ Degenerates (table B 1) (table B 0) := by
  cases s with
  | zero =>
    constructor
    · apply (family3 0).curve B (l := fun t ↦ cubic 1 t 0) (f := rep 0 2)
        (poly_cubic (const 1) param (const 0))
      filter_upwards [eventually_cofinite_ne (0 : ℂ),eventually_cofinite_ne (3/4 : ℂ)]
        with t ht ht'
      intro A _ w
      have hh : 4*t ≠ 3*(1 : ℂ)^2 := by
        intro he
        apply ht'
        linear_combination he/4
      simpa only [if_neg hh] using pivot w ht
    apply (family3 0).curve B (l := fun t ↦ cubic t 0 0) (f := rep 0 1)
      (poly_cubic param (const 0) (const 0))
    filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
    exact fun _ w ↦ double w ht
  | succ s =>
    constructor
    · apply (family3 (s+1)).curve B (l := fun t ↦ cubic 0 1 t) (f := rep (s+1) 2)
        (poly_cubic (const 0) (const 1) param)
      filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
      intro A _ w
      simpa only [if_pos ht] using long w
    apply (family3 (s+1)).curve B (l := fun t ↦ cubic 0 t 0) (f := rep (s+1) 1)
      (poly_cubic (const 0) param (const 0))
    filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
    intro A _ w
    simpa only [if_neg (not_not.mpr rfl),if_pos ht] using long w

end FiniteHilbert.ScalarTail.Three
