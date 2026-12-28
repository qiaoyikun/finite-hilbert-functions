import FiniteHilbert.TernaryTable

/-! Reducing the companion's binary choices to the ten disjoint labels of F12. -/

noncomputable section
open HilbertModality HilbertModality.Ternary
namespace FiniteHilbert.Twelve

def sd (a u : ℂ) : Pair := ⟨a,0,1,0,u,0,0⟩
def cube (a u v w : ℂ) : Pair := ⟨a,0,0,0,u,v,w⟩

def rep : Fin 10 → Pair :=
  ![sd 1 1,sd 1 0,sd 0 1,sd 0 0,cube 1 0 0 1,cube 1 0 1 0,cube 1 0 0 0,
    cube 0 0 1 0,cube 0 1 0 0,cube 0 0 0 0]

variable {e s : ℕ} {A : LocalModel} {a u v w : ℂ}

theorem scale_first (h : Has A e a 0 1 0 u 0 0) (he : 4 ≤ e) (hu : u ≠ 0) :
    (sd a 1).Has A e := by
  simpa only [mul_zero,inv_mul_cancel₀ hu] using h.weight he (inv_ne_zero hu)

/-- Remove the two polar coefficients. -/
theorem polar (h : Has A e a 0 1 0 u v w) (hn : maximal A^(e+1) = ⊥) (he : 4 ≤ e) :
    (sd a (u + -w*a)).Has A e := by
  have hh := ((h.shift hn he (-w)).flip.shift hn he (-v)).flip
  simp only [mul_one,mul_zero,add_zero,add_neg_cancel] at hh
  exact hh

theorem cube_last (h : Has A e 1 0 0 0 u v w) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (hw : w ≠ 0) : (rep 4).Has A e := by
  have hh := h.mix (-v/w)
  simp only [mul_zero,add_zero,div_mul_cancel₀ _ hw,add_neg_cancel] at hh
  have h' := (hh.shift hn he (-(u + 2*(-v/w)*v + (-v/w)^2*w))).weight he (inv_ne_zero hw)
  simp only [mul_one,mul_zero,add_zero,add_neg_cancel,inv_mul_cancel₀ hw] at h'
  exact h'

theorem cube_mid (h : Has A e 1 0 0 0 u v 0) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (hv : v ≠ 0) : (rep 5).Has A e := by
  have hh := (h.shift hn he (-u)).weight he (inv_ne_zero hv)
  simp only [mul_one,mul_zero,add_zero,add_neg_cancel,inv_mul_cancel₀ hv] at hh
  exact hh

theorem cube_low (h : Has A e 1 0 0 0 u 0 0) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) : (rep 6).Has A e := by
  have hh := h.shift hn he (-u)
  simp only [mul_one,mul_zero,add_zero,add_neg_cancel] at hh
  exact hh

theorem zero_cross (h : Has A e 0 0 0 0 u v 0) (he : 4 ≤ e) (hv : v ≠ 0) :
    (rep 7).Has A e := by
  have hh := (h.mix (-u/(2*v))).weight he (inv_ne_zero hv)
  have h0 : u+2*(-u/(2*v))*v = 0 := by field_simp; ring
  simp only [mul_zero,add_zero,h0,inv_mul_cancel₀ hv] at hh
  exact hh

theorem zero_single (h : Has A e 0 0 0 0 u 0 0) (he : 4 ≤ e) (hu : u ≠ 0) :
    (rep 8).Has A e := by
  have hh := h.weight he (inv_ne_zero hu)
  simp only [mul_zero,inv_mul_cancel₀ hu] at hh
  exact hh

theorem zero_diag (h : Has A e 0 0 0 0 u 0 w) (he : 4 ≤ e) (hu : u ≠ 0) (hw : w ≠ 0) :
    (rep 7).Has A e := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-u/w) (by decide : 0 < 2)
  have ht0 : t ≠ 0 := fun hz ↦ div_ne_zero (neg_ne_zero.mpr hu) hw
    (by rw [← ht,hz];norm_num)
  have hh := (h.mix t).flip
  simp only [mul_zero,add_zero,zero_add,ht,div_mul_cancel₀ _ hw,add_neg_cancel] at hh
  exact zero_cross hh he (mul_ne_zero ht0 hw)

theorem zero_normal (h : Has A e 0 0 0 0 u v w) (he : 4 ≤ e) :
    ∃ i, (rep i).Has A e := by
  by_cases hw : w = 0
  · subst w
    by_cases hv : v = 0
    · subst v
      by_cases hu : u = 0
      · subst u;exact ⟨9,h⟩
      exact ⟨8,zero_single h he hu⟩
    exact ⟨7,zero_cross h he hv⟩
  have hh := h.mix (-v/w)
  simp only [mul_zero,add_zero,div_mul_cancel₀ _ hw,add_neg_cancel] at hh
  by_cases hx : u + 2*(-v/w)*v + (-v/w)^2*w = 0
  · rw [hx] at hh
    exact ⟨8,zero_single hh.flip he hw⟩
  exact ⟨7,zero_diag hh he hx hw⟩

theorem normal (ha : HasHilbert A (Ternary.F s)) : ∃ i, (rep i).Has A (s+4) := by
  have hn := ha.2.2.1
  rw [Ternary.degree] at hn
  have he : 4 ≤ s+4 := by omega
  obtain ⟨a,c,u,v,w,ha,hc,_,_,_,h⟩ := Ternary.normal ha
  rcases hc with rfl|rfl
  · rcases ha with rfl|rfl
    · exact zero_normal h he
    by_cases hw : w = 0
    · subst w
      by_cases hv : v = 0
      · subst v; exact ⟨6,cube_low h hn he⟩
      exact ⟨5,cube_mid h hn he hv⟩
    exact ⟨4,cube_last h hn he hw⟩
  have hh := polar h hn he
  by_cases hu : u + -w*a = 0
  · rw [hu] at hh
    rcases ha with rfl|rfl
    · exact ⟨3,hh⟩
    exact ⟨1,hh⟩
  have hf := scale_first hh he hu
  rcases ha with rfl|rfl
  · exact ⟨2,hf⟩
  exact ⟨0,hf⟩

end FiniteHilbert.Twelve
