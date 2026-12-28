import FiniteHilbert.PencilOrbit

/-! A pencil containing a reduced singular conic. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace FiniteHilbert.Pencils

variable {a b c d e f : ℂ}

theorem root (ha : a ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ a*t^2 = 1 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  refine ⟨t,fun he ↦ inv_ne_zero ha (by rw [← ht,he];norm_num),?_⟩
  rw [ht,mul_inv_cancel₀ ha]

theorem switch : InvertibleMap (fun v : V ↦ (v.2.1,v.1,v.2.2)) := by
  apply gl
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h ⊢
    tauto

theorem exchange : InvertibleMap (fun v : W ↦ (v.2,v.1)) :=
  ⟨LinearEquiv.prodComm _ _ _,fun _ ↦ rfl⟩

theorem swap_split (a b c d e f : ℂ) :
    EquivPair (splitPair a b c d e f) (splitPair b a c d f e) := by
  apply EquivPair.of_move switch gl_id
  intro x y z
  simp only [splitPair,id,Prod.mk.injEq]
  constructor <;> ring

theorem diagonal (a b c d : ℂ) (hc : c ≠ 0) :
    EquivPair (splitPair a b c d 0 0)
      (shape (if a = 0 then (if b = 0 then 2 else 1) else if b = 0 then 1 else 0)) := by
  obtain ⟨r,i,hr,hi⟩ := scaled a
  obtain ⟨s,j,hs,hj⟩ := scaled b
  obtain ⟨t,ht,ht'⟩ := root hc
  have h : EquivPair (splitPair a b c d 0 0) (splitPair (bit i) (bit j) 1 0 0 0) := by
    apply EquivPair.of_move (triangular hr hs ht 0 0)
      (lower (mul_ne_zero hr hs) one_ne_zero (d*r*s))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,← hi,← hj]
    constructor
    · ring
    linear_combination z^2*ht'
  have hu : a = 0 ↔ bit i = 0 := by rw [← hi]; simp [hr]
  have hv : b = 0 ↔ bit j = 0 := by rw [← hj]; simp [hs]
  apply h.trans
  rw [if_congr hu rfl rfl,if_congr hv rfl rfl,if_congr hv rfl rfl]
  cases i <;> cases j <;> simp [bit]
  · convert EquivPair.refl (shape 2) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair]
  · apply (swap_split _ _ _ _ _ _).trans
    convert EquivPair.refl (shape 1) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair]
  · convert EquivPair.refl (shape 1) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair]
  convert EquivPair.refl (shape 0) using 1
  funext ⟨x,y,z⟩;simp [shape,splitPair]

private theorem rotate : InvertibleMap
    (fun v : V ↦ (v.1+v.2.1,v.1-v.2.1,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff,sub_eq_zero] at h
  obtain ⟨hs,rfl,rfl⟩ := h
  have hx : x = 0 := by linear_combination hs/2
  simp [Prod.ext_iff,hx]

private theorem rotate_out : InvertibleMap (fun v : W ↦ (v.1-v.2,2*v.1+2*v.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y⟩ h
  simp [Prod.ext_iff,sub_eq_zero] at h
  obtain ⟨rfl,he⟩ := h
  have hx : x = 0 := by linear_combination he/4
  simp [Prod.ext_iff,hx]

theorem binary_line (a b d : ℂ) : Listed (splitPair a b 0 d 0 0) := by
  obtain ⟨r,i,hr,hi⟩ := scaled a
  obtain ⟨s,j,hs,hj⟩ := scaled b
  have h : EquivPair (splitPair a b 0 d 0 0) (splitPair (bit i) (bit j) 0 0 0 0) := by
    apply EquivPair.of_move (triangular hr hs one_ne_zero 0 0)
      (lower (mul_ne_zero hr hs) one_ne_zero (d*r*s))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,← hi,← hj]
    constructor <;> ring
  have h7 : Listed (splitPair 1 0 0 0 0 0) := by
    refine fun _ ↦ ⟨7,EquivPair.of_move gl_id exchange ?_⟩
    intro x y z; simp [splitPair,shape]
  apply h.listed
  cases i <;> cases j
  · exact second_zero (by rintro ⟨x,y,z⟩;simp [bit,splitPair])
  · exact (swap_split _ _ _ _ _ _).listed h7
  · exact h7
  refine fun _ ↦ ⟨6,EquivPair.of_move rotate rotate_out ?_⟩
  intro x y z
  simp [splitPair,bit,shape,Prod.ext_iff];constructor <;> ring

private theorem cross_in : InvertibleMap
    (fun v : V ↦ (v.1+Complex.I*v.2.2,v.1-Complex.I*v.2.2,v.2.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  rintro ⟨x,y,z⟩ h
  simp [Prod.ext_iff] at h
  obtain ⟨h1,h2,rfl⟩ := h
  have hx : x = 0 := by linear_combination (h1+h2)/2
  simp [hx,Complex.I_ne_zero] at h1
  simp [Prod.ext_iff,hx,h1]

private theorem cross_out : InvertibleMap (fun v : W ↦ (v.2,2*v.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; ring
  · intros; simp [Prod.ext_iff,smul_eq_mul]; ring
  rintro ⟨x,y⟩ h
  simp [Prod.ext_iff] at h ⊢
  tauto

theorem cross (a b d : ℂ) (he : e ≠ 0) (hf : f ≠ 0) :
    EquivPair (splitPair a b 0 d e f) (shape 1) := by
  have h : EquivPair (splitPair a b 0 d e f) (splitPair 0 0 0 0 1 1) := by
    apply EquivPair.of_move (triangular (inv_ne_zero he) (inv_ne_zero hf)
      one_ne_zero (-a*(e⁻¹)^2) (-b*(f⁻¹)^2))
      (lower (mul_ne_zero (inv_ne_zero he) (inv_ne_zero hf)) one_ne_zero
        (d*e⁻¹*f⁻¹-b*(f⁻¹)^2-a*(e⁻¹)^2))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,mul_zero,zero_mul,mul_inv_cancel_left₀ he,
      mul_inv_cancel_left₀ hf]
    constructor <;> ring
  apply h.trans
  apply EquivPair.of_move cross_in cross_out
  intro x y z
  simp [splitPair,shape,Prod.ext_iff]
  constructor
  · linear_combination -z^2*Complex.I_sq
  ring

theorem single_cross (a b d : ℂ) (he : e ≠ 0) :
    EquivPair (splitPair a b 0 d e 0) (shape (if b = 0 then 5 else 3)) := by
  obtain ⟨s,j,hs,hj⟩ := scaled b
  have h : EquivPair (splitPair a b 0 d e 0) (splitPair 0 (bit j) 0 0 1 0) := by
    apply EquivPair.of_move (triangular (inv_ne_zero he) hs one_ne_zero (-a*(e⁻¹)^2) 0)
      (lower (mul_ne_zero (inv_ne_zero he) hs) one_ne_zero (d*e⁻¹*s))
    intro x y z
    simp only [splitPair,Prod.mk.injEq,← hj,mul_inv_cancel_left₀ he]
    constructor <;> ring
  have hv : b = 0 ↔ bit j = 0 := by rw [← hj]; simp [hs]
  apply h.trans
  rw [if_congr hv rfl rfl]
  cases j <;> simp [bit]
  · convert EquivPair.refl (shape 5) using 1
    funext ⟨x,y,z⟩;simp [shape,splitPair,bit]
  convert EquivPair.refl (shape 3) using 1
  funext ⟨x,y,z⟩;simp [shape,splitPair,bit]

theorem split_listed (a b c d e f : ℂ) : Listed (splitPair a b c d e f) := by
  by_cases hc : c = 0
  · subst c
    by_cases he : e = 0
    · subst e
      by_cases hf : f = 0
      · subst f;exact binary_line a b d
      exact fun _ ↦ ⟨_,(swap_split _ _ _ _ _ _).trans (single_cross b a d hf)⟩
    by_cases hf : f = 0
    · subst f;exact fun _ ↦ ⟨_,single_cross a b d he⟩
    exact fun _ ↦ ⟨_,cross a b d he hf⟩
  have h : EquivPair (splitPair a b c d e f)
      (splitPair (a-e^2/(4*c)) (b-f^2/(4*c)) c 0 0 0) := by
    apply EquivPair.of_move (triangular one_ne_zero one_ne_zero one_ne_zero (-e/(2*c)) (-f/(2*c)))
      (lower one_ne_zero one_ne_zero (d-e*f/(2*c)))
    intro x y z
    simp only [splitPair,Prod.mk.injEq]
    constructor
    · ring
    field_simp
    ring
  exact fun _ ↦ ⟨_,h.trans (diagonal _ _ _ _ hc)⟩

end FiniteHilbert.Pencils
