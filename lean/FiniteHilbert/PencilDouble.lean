import FiniteHilbert.PencilSplit

/-! Pencils containing a square, and removal of redundant companion codes. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace FiniteHilbert.Pencils

variable {a b c d e f : ℂ}

def dbl (a b c d e f : ℂ) : Pair
  | (x,y,z) => (x^2,a*x^2 + b*y^2 + c*z^2 + d*x*y + e*x*z + f*y*z)

theorem swap_dbl (a b c d e f : ℂ) :
    EquivPair (dbl a b c d e f) (dbl a c b e d f) := by
  have h : InvertibleMap (fun v : V ↦ (v.1,v.2.2,v.2.1)) :=
    ⟨(LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.prodComm _ _ _),fun _ ↦ rfl⟩
  apply EquivPair.of_move h gl_id
  intro x y z
  simp [dbl];ring

theorem shear {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) (u v : ℂ) :
    InvertibleMap (fun p : V ↦ (p.1,r*p.2.1 + u*p.1,s*p.2.2 + v*p.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h
    obtain ⟨rfl,h⟩ := h
    simpa [Prod.ext_iff,hr,hs] using h

theorem eliminate (a d c e : ℂ) (hb : b ≠ 0) :
    EquivPair (dbl a b c d e 0) (dbl 0 1 c 0 e 0) := by
  obtain ⟨r,hr,hr'⟩ := root hb
  let u := -d/(2*b)
  apply EquivPair.of_move (shear hr one_ne_zero u 0)
    (lower one_ne_zero one_ne_zero (a+b*u^2+d*u))
  intro x y z
  simp [dbl]
  have he : 2*b*u + d = 0 := by unfold u;field_simp;ring
  linear_combination y^2*hr' + r*x*y*he

private theorem split_diag :
    EquivPair (dbl 0 1 1 0 0 0) (shape 2) := by
  have hi : InvertibleMap (fun v : V ↦ (v.2.2,v.1+v.2.1,Complex.I*(v.1-v.2.1))) := by
    apply gl
    · intros; simp [Prod.ext_iff];repeat' first | constructor | ring1
    · intros; simp [Prod.ext_iff,smul_eq_mul];repeat' first | constructor | ring1
    rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff,Complex.I_ne_zero,sub_eq_zero] at h
    obtain ⟨rfl,hs,rfl⟩ := h
    have hx : x = 0 := by linear_combination hs/2
    simp [Prod.ext_iff,hx]
  have ho : InvertibleMap (fun w : W ↦ (w.2,4*w.1)) := by
    apply gl
    · intros; simp [Prod.ext_iff];ring
    · intros; simp [Prod.ext_iff,smul_eq_mul];ring
    rintro ⟨x,y⟩ h
    simp [Prod.ext_iff] at h ⊢
    tauto
  apply EquivPair.of_move hi ho
  intro x y z
  simp [dbl,shape,mul_pow,Complex.I_sq]
  ring

theorem double_regular (a d e : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) :
    EquivPair (dbl a b c d e 0) (shape 2) :=
  (eliminate a d c e hb).trans ((swap_dbl _ _ _ _ _ _).trans
    ((eliminate 0 e _ _ hc).trans split_diag))

theorem double_rank_one (a d e : ℂ) (hb : b ≠ 0) :
    EquivPair (dbl a b 0 d e 0) (shape (if e = 0 then 6 else 4)) := by
  apply (eliminate _ _ _ _ hb).trans
  by_cases he : e = 0
  · rw [if_pos he,he]
    apply EquivPair.of_move gl_id gl_id
    intro x y z;simp [dbl,shape]
  rw [if_neg he]
  apply EquivPair.of_move (shear one_ne_zero (inv_ne_zero he) 0 0) gl_id
  intro x y z
  simp [dbl,shape]
  field_simp
  ring

theorem double_line (a e : ℂ) (hd : d ≠ 0) :
    EquivPair (dbl a 0 0 d e 0) (shape 7) := by
  have hv : InvertibleMap (fun v : V ↦ (v.1,d⁻¹*(v.2.1-e*v.2.2),v.2.2)) := by
    apply gl
    · intros; simp [Prod.ext_iff];ring
    · intros; simp [Prod.ext_iff,smul_eq_mul];ring
    rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff,hd,sub_eq_zero] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp
  apply EquivPair.of_move hv (lower one_ne_zero one_ne_zero a)
  intro x y z
  simp [dbl,shape]
  field_simp
  ring

theorem diagonal_listed (a b c d e : ℂ) : Listed (dbl a b c d e 0) := by
  by_cases hb : b = 0
  · subst b
    by_cases hc : c = 0
    · subst c
      by_cases hd : d = 0
      · subst d
        by_cases he : e = 0
        · subst e
          intro h
          exact (one_ne_zero (full_iff.mp h (-a) 1
            (by rintro ⟨x,y,z⟩;simp [dbl]) |>.2)).elim
        exact fun _ ↦ ⟨7,(swap_dbl _ _ _ _ _ _).trans (double_line _ _ he)⟩
      exact fun _ ↦ ⟨7,double_line _ _ hd⟩
    exact fun _ ↦ ⟨_,(swap_dbl _ _ _ _ _ _).trans (double_rank_one _ _ _ hc)⟩
  by_cases hc : c = 0
  · subst c;exact fun _ ↦ ⟨_,double_rank_one _ _ _ hb⟩
  exact fun _ ↦ ⟨2,double_regular _ _ _ hb hc⟩

private theorem complete_square (a b d e f : ℂ) (hc : c ≠ 0) :
    Listed (dbl a b c d e f) := by
  let u := -f/(2*c)
  apply EquivPair.listed _ (diagonal_listed a (b+c*u^2+f*u) c (d+e*u) e)
  apply EquivPair.of_move (triangular one_ne_zero one_ne_zero one_ne_zero 0 u) gl_id
  intro x y z
  simp [dbl]
  have h : 2*c*u+f = 0 := by unfold u;field_simp;ring
  linear_combination y*z*h

theorem double_listed (a b c d e f : ℂ) : Listed (dbl a b c d e f) := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      by_cases hf : f = 0
      · subst f;exact diagonal_listed _ _ _ _ _
      apply EquivPair.listed _ ((swap_dbl a f 0 (d+e) e f).listed
        (complete_square a 0 e (d+e) f hf))
      apply EquivPair.of_move (triangular one_ne_zero one_ne_zero one_ne_zero 0 1) gl_id
      intro x y z
      simp [dbl];ring
    exact (swap_dbl _ _ _ _ _ _).listed (complete_square a 0 e d f hb)
  exact complete_square _ _ _ _ _ hc

theorem model_listed (i : Code) : Listed (model i) := by
  obtain ⟨s,t,a,b,c,d,e,f⟩ := i
  cases t
  · cases s
    · exact first_zero (by rintro ⟨x,y,z⟩; simp [model,bit])
    apply EquivPair.listed _ (double_listed (bit a) (bit b) (bit c) (bit d) (bit e) (bit f))
    apply EquivPair.of_move gl_id gl_id
    intro x y z;simp [model,bit,dbl]
  let u := bit s
  apply EquivPair.listed _ (split_listed (bit a+bit b*u^2-bit d*u) (bit b) (bit c)
    (bit d-2*bit b*u) (bit e-bit f*u) (bit f))
  apply EquivPair.of_move (shear one_ne_zero one_ne_zero (-u) 0) gl_id
  intro x y z
  simp only [model,u,splitPair,id,Prod.mk.injEq,show bit true = 1 from rfl]
  constructor <;> ring

theorem normal (P : Pair) (h : Done P) (hp : Full P) : ∃ i, EquivPair P (shape i) := by
  obtain ⟨i,g,h,hh⟩ := h
  exact EquivPair.listed (Q := model i) ⟨g,h,hh⟩ (model_listed i) hp

end FiniteHilbert.Pencils
