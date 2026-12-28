import FiniteHilbert.ScalarFamily

/-! Five affine types of the binary quadratic on the quartic tail. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module Filter
namespace FiniteHilbert.ScalarTail

namespace Four

variable {e s : ℕ} {A : LocalModel} {a b c : ℂ}

def rep : Fin 5 → Coeff := ![quartic 1 0 1, quartic 0 0 1, quartic 0 1 0,
  quartic 1 0 0, quartic 0 0 0]

theorem scale (w : Form A e 4 (quartic a b c)) (hd : 4 < e) {u t a' b' c' : ℂ}
    (ht : t ≠ 0) (hu : u ≠ 0)
    (ha : t^2*a = u*a') (hb : t^3*b = u*b') (hc : t^4*c = u*c') :
    Form A e 4 (quartic a' b' c') := by
  apply w.scale hd ht hu
  intro q hq hl
  rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl|rfl|rfl|rfl
  · simp [quartic]
  · exact ha
  · exact hb
  · exact hc

theorem move (w : Form A e 4 (quartic a b c)) (hd : 4 < e) (u : ℂ) :
    Form A e 4 (quartic (a+2*u*b+u^2*c) (b+u*c) c) :=
  (quartic_iff w.nil).mpr (((quartic_iff w.nil).mp w).move w.nil hd u)

theorem normalize (w : Form A e 4 (quartic a b c)) (hd : 4 < e) :
    Form A e 4 (rep (if c ≠ 0 then (if a*c = b^2 then 1 else 0)
      else if b ≠ 0 then 2 else if a ≠ 0 then 3 else 4)) := by
  by_cases hc : c ≠ 0
  · rw [if_pos hc]
    have h := move w hd (-b/c)
    rw [div_mul_cancel₀ _ hc,add_neg_cancel,
      show a+2*(-b/c)*b+(-b/c)^2*c = (a*c-b^2)/c by field_simp; ring] at h
    by_cases he : a*c = b^2
    · rw [if_pos he]
      rw [he,sub_self,zero_div] at h
      exact scale (a' := 0) (b' := 0) (c' := 1) h hd one_ne_zero hc
        (by simp) (by simp) (by simp)
    rw [if_neg he]
    have hn := div_ne_zero (sub_ne_zero.mpr he) hc
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((a*c-b^2)/c/c) (by decide : 0 < 2)
    have ht0 : t ≠ 0 := by
      intro he'
      exact div_ne_zero hn hc (by rw [← ht, he']; norm_num)
    refine scale (a' := 1) (b' := 0) (c' := 1) h hd ht0
      (mul_ne_zero (pow_ne_zero 2 ht0) hn) (by simp) (by simp) ?_
    rw [show t^4 = t^2*t^2 by ring,mul_assoc,ht,div_mul_cancel₀ _ hc,mul_one]
  rw [if_neg hc]
  replace hc := not_not.mp hc
  subst c
  by_cases hb : b ≠ 0
  · rw [if_pos hb]
    have h := move w hd (-a/(2*b))
    rw [mul_zero,add_zero,mul_zero,add_zero,
      show a+2*(-a/(2*b))*b = 0 by field_simp; ring] at h
    exact scale (a' := 0) (b' := 1) (c' := 0) h hd one_ne_zero hb
      (by simp) (by simp) (by simp)
  rw [if_neg hb]
  replace hb := not_not.mp hb
  subst b
  by_cases ha : a ≠ 0
  · rw [if_pos ha]
    exact scale (a' := 1) (b' := 0) (c' := 0) w hd one_ne_zero ha
      (by simp) (by simp) (by simp)
  rw [if_neg ha]
  rw [not_not.mp ha] at w
  exact w

abbrev BasisAt (s : ℕ) := Frame (s+5) 4 (radicalDim (Quartic.F s))
variable (B : BasisAt s)

def table (i : Fin 5) := law B (rep i)

theorem cover (β) (h : β ∈ X (Quartic.F s)) : ∃ i, β ∈ lawOrbit (table B i) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ h
  obtain ⟨a,b,c,w⟩ := (family4 s).normal ha
  change Form A _ 4 (quartic a b c) at w
  obtain ⟨_,_,hw⟩ := normalize w (by omega)
  exact ⟨_,(isomorphic_iff_lawOrbit (hw.models B ha (by decide) (by omega)) hm).mp
    ⟨AlgEquiv.refl⟩⟩

theorem arc {a b c : ℂ → ℂ} {i j : Fin 5}
    (ha : ScalarCurve a) (hb : ScalarCurve b) (hc : ScalarCurve c)
    (h0 : rep j = quartic (a 0) (b 0) (c 0))
    (h : ∀ t, t ≠ 0 → (if c t ≠ 0 then (if a t*c t = b t^2 then 1 else 0)
      else if b t ≠ 0 then 2 else if a t ≠ 0 then 3 else 4) = i) :
    Degenerates (table B i) (table B j) := by
  unfold table
  rw [h0]
  apply (family4 s).curve B (l := fun t ↦ quartic (a t) (b t) (c t))
  · intro q
    unfold quartic
    by_cases hq : q = 1
    · simp only [if_pos hq]
      exact ScalarCurve.const _
    simp only [if_neg hq]
    exact poly_cubic ha hb hc _
  filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
  intro A _ w
  rw [← h t ht]
  exact normalize w (by omega)

open ScalarCurve in
theorem edges :
    Degenerates (table B 0) (table B 1) ∧ Degenerates (table B 0) (table B 2) ∧
    Degenerates (table B 1) (table B 3) ∧ Degenerates (table B 2) (table B 3) ∧
    Degenerates (table B 3) (table B 4) := by
  refine ⟨arc B param (const 0) (const 1) rfl ?_,arc B (const 0) (const 1) param rfl ?_,
    arc B (const 1) param (param.pow 2) (by simp [rep]) ?_,
    arc B (const 1) param (const 0) rfl ?_,arc B param (const 0) (const 0) rfl ?_⟩ <;>
    intro t ht <;> simp [ht]

end Four
end FiniteHilbert.ScalarTail
