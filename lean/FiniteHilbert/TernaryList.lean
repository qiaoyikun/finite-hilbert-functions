import FiniteHilbert.NodalMember

noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

theorem axis (ha : a ≠ 0) (g : ℂ) : Listed (cubic a 0 0 0 0 0 g) := by
  by_cases hg : g = 0
  · refine .inr ⟨.double,via (shear 0 0 0) ha ?_⟩
    intro v
    simp [cubic,Vertex.form,hg,mul_assoc]
  obtain ⟨s,hs,he⟩ := solvePow ha hg (show 0 < 2 by decide)
  refine .inr ⟨.concurrent,via (diag hs one_ne_zero one_ne_zero) hg ?_⟩
  rintro ⟨x,y,z⟩
  simp only [cubic,Vertex.form]
  linear_combination x^2*z*he

theorem double_contact (ha : a ≠ 0) (hf : f ≠ 0) (g : ℂ) :
    Listed (cubic a 0 0 0 0 f g) := by
  obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hf) g
  have h : Listed (cubic a 0 0 0 0 f 0) := by
    obtain ⟨t,ht⟩ := solve hf a
    have hne : t ≠ 0 := by intro hz; simp [hz] at ht; exact ha ht
    refine .inr ⟨.tangent,via (diag one_ne_zero hne one_ne_zero) ha ?_⟩
    intro v
    simp only [cubic,Vertex.form,ht]
    ring
  refine move (shear 0 0 s) ?_ h
  intros; simp only [cubic]; ring

theorem split_crossing (g : ℂ) : Listed (cubic 1 0 0 0 (-1) 0 g) := by
  refine move split ?_ (crossing_right g)
  intros; simp only [cubic,crossing]; ring

theorem line_conic (ha : a ≠ 0) (e f g : ℂ) : Listed (cubic a 0 0 0 e f g) := by
  by_cases he : e = 0
  · subst e
    by_cases hf : f = 0
    · subst f; exact axis ha _
    exact double_contact ha hf _
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-2:ℂ) ≠ 0 by norm_num) he) f
  have h : Listed (cubic a 0 0 0 e 0 (g-e*u^2)) := by
    obtain ⟨s,hs,hp⟩ := solvePow ha one_ne_zero (show 0 < 2 by decide)
    obtain ⟨t,ht,hq⟩ := solvePow he (show (-1:ℂ) ≠ 0 by norm_num) (show 0 < 2 by decide)
    refine move (diag hs ht one_ne_zero) ?_ (split_crossing (g-e*u^2))
    intro x y z
    simp only [cubic]
    linear_combination x^2*z*hp + y^2*z*hq
  refine move (shear 0 0 u) ?_ h
  intros; simp only [cubic]; ring

end FiniteHilbert.TernaryCubic

noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

theorem depressed (ha : a ≠ 0) (hd : d ≠ 0) (f g : ℂ) :
    Listed (cubic a 0 0 d 0 f g) := by
  obtain ⟨s,hs,hp⟩ := solvePow ha one_ne_zero (show 0 < 2 by decide)
  obtain ⟨t,ht,hq⟩ := solvePow hd one_ne_zero (show 0 < 3 by decide)
  refine move (diag hs ht one_ne_zero) ?_ (weier_listed (f*t) g)
  intro x y z
  simp only [cubic,weier]
  linear_combination x^2*z*hp + y^3*hq

theorem branchA (ha : a ≠ 0) (d e f g : ℂ) :
    Listed (cubic a 0 0 d e f g) := by
  by_cases hd : d = 0
  · subst d; exact line_conic ha _ _ _
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-3:ℂ) ≠ 0 by norm_num) hd) e
  refine move (shear 0 0 u) ?_ (depressed ha hd (f-3*d*u^2) (g+f*u-2*d*u^3))
  intros; simp only [cubic]; ring

theorem branchB (hb : b ≠ 0) (c d e f g : ℂ) :
    Listed (cubic 0 b c d e f g) := by
  have aux (E F G : ℂ) : Listed (cubic 0 b 0 d E F G) := by
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hb) E
    obtain ⟨t,rfl⟩ := solve (neg_ne_zero.mpr hb) F
    have h : Listed (cubic 0 b 0 d 0 0 G) := by
      refine move (diag (inv_ne_zero hb) one_ne_zero one_ne_zero) ?_ (crossing_listed d G)
      intros; simp [cubic,crossing,← mul_assoc,hb]
    refine move (shear s t 0) ?_ h
    intros; simp only [cubic]; ring
  obtain ⟨u,rfl⟩ := solve (neg_ne_zero.mpr hb) c
  refine move (shear 0 0 u) ?_ (aux (e+3*d*u) (f+2*e*u+3*d*u^2)
    (g+f*u+e*u^2+d*u^3))
  intros; simp only [cubic]; ring

theorem branchC (hc : c ≠ 0) (d e f g : ℂ) :
    Listed (cubic 0 0 c d e f g) := by
  have aux (E F G : ℂ) (h : Listed (cubic 0 0 c d E 0 0)) :
      Listed (cubic 0 0 c d E F G) := by
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hc) F
    obtain ⟨t,rfl⟩ := solve (neg_ne_zero.mpr hc) G
    refine move (shear s t 0) ?_ h
    intros; simp only [cubic]; ring
  by_cases hd : d = 0
  · apply aux
    by_cases he : e = 0
    · refine move swapXZ ?_ (axis hc 0)
      intros; simp only [cubic,he,hd]; ring
    refine move swapXY ?_ (double_contact he hc 0)
    intros; simp only [cubic,hd]; ring
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-3:ℂ) ≠ 0 by norm_num) hd) e
  refine move (shear 0 0 u) ?_ (aux 0 (f-3*d*u^2) (g+f*u-2*d*u^3) ?_)
  · intros; simp only [cubic]; ring
  refine move swapXZ ?_ (depressed hc hd 0 0)
  intros; simp only [cubic]; ring

end FiniteHilbert.TernaryCubic

noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

open Polynomial in
theorem cubic_root (hd : d ≠ 0) (e f g : ℂ) :
    ∃ s : ℂ, d*s^3+e*s^2+f*s+g = 0 := by
  let p : Polynomial ℂ := C d*Polynomial.X^3 + C e*Polynomial.X^2 +
    C f*Polynomial.X^1 + C g
  have hu : p.degree ≠ 0 := by
    intro h
    have hn := coeff_eq_zero_of_degree_lt (p := p) (n := 3) (by rw [h]; norm_num)
    simp only [p,coeff_add,coeff_C_mul_X_pow,coeff_C] at hn
    norm_num at hn
    exact hd hn
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root p hu
  rw [Polynomial.IsRoot] at hs
  refine ⟨s,?_⟩
  simpa only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X,pow_one] using hs

theorem with_factor (e f g : ℂ) : Listed (cubic 0 0 0 0 e f g) := by
  by_cases he : e = 0
  · subst e
    by_cases hf : f = 0
    · subst f
      by_cases hg : g = 0
      · left; ext v; simp [cubic,hg]
      refine .inr ⟨.pure,via (shear 0 0 0) hg ?_⟩
      intro v; simp [Vertex.form,cubic]
    obtain ⟨s,rfl⟩ := solve (neg_ne_zero.mpr hf) g
    refine move (shear 0 0 s) ?_ (show Listed (cubic 0 0 0 0 0 f 0) from ?_)
    · intros; simp only [cubic]; ring
    refine move swapYZ ?_ (show Listed (cubic 0 0 0 0 f 0 0) from ?_)
    · intros; simp only [cubic]; ring
    refine move swapXY ?_ (axis hf 0)
    intros; simp only [cubic]; ring
  obtain ⟨u,rfl⟩ := solve (mul_ne_zero (show (-2:ℂ) ≠ 0 by norm_num) he) f
  refine move (shear 0 0 u) ?_ (show Listed (cubic 0 0 0 0 e 0 (g-e*u^2)) from ?_)
  · intros; simp only [cubic]; ring
  refine move swapXY ?_ (axis he (g-e*u^2))
  intros; simp only [cubic]; ring

theorem binary_listed (d e f g : ℂ) : Listed (cubic 0 0 0 d e f g) := by
  by_cases hd : d = 0
  · subst d; exact with_factor _ _ _
  obtain ⟨s,hs⟩ := cubic_root hd e f g
  refine move (shear 0 0 s) ?_ (show Listed (cubic 0 0 0 d (e+3*d*s)
    (f+2*e*s+3*d*s^2) 0) from ?_)
  · intro x y z; simp only [cubic]; linear_combination z^3*hs
  refine move swapYZ ?_ (with_factor (f+2*e*s+3*d*s^2) (e+3*d*s) d)
  intros; simp only [cubic]; ring

/-- Exhaustion in the coordinates of the companion flex theorem. -/
theorem flex_listed (a b c d e f g : ℂ) : Listed (cubic a b c d e f g) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hc : c = 0
      · subst c; exact binary_listed _ _ _ _
      exact branchC hc _ _ _ _
    exact branchB hb _ _ _ _ _
  have hn : -2*a ≠ 0 := mul_ne_zero (by norm_num) ha
  obtain ⟨s,rfl⟩ := solve hn b
  obtain ⟨t,rfl⟩ := solve hn c
  refine move (shear s t 0) ?_ (branchA ha d (e-a*s^2) (f-2*a*s*t) (g-a*t^2))
  intros; simp only [cubic]; ring

theorem normal_form (S : PlaneCubic.Sym 3) (hn : ∃ x, S.T x x x ≠ 0) :
    ∃ (v : Vertex) (G : V ≃ₗ[ℂ] Vec 3) (c : ℂ), c ≠ 0 ∧
      ∀ x, S.T (G x) (G x) (G x) = c*v.form x := by
  obtain ⟨L,a,b,c,d,e,f,g,hL⟩ := PlaneCubic.shape S
  rcases flex_listed a b c d e f g with hz | ⟨v,M,t,ht,hM⟩
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨x,rfl⟩ := L.surjective y
    exact (hy (by rw [hL,hz]; rfl)).elim
  refine ⟨v,M.trans L,t,ht,fun x ↦ ?_⟩
  rw [LinearEquiv.trans_apply,hL,hM]

end FiniteHilbert.TernaryCubic
