import HilbertModality.CubicLines

/-!
# Projective labels for plane cubics

The singular irreducible member of the regular family has parameter
`some (-27/4)`. The parameter records [A³ : B²] in short Weierstrass form.
-/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

open scoped Classical

inductive Vertex where
  | pure
  | double
  | concurrent
  | triangle
  | tangent
  | secant
  | cusp
  | regular (t : Option ℂ)

def node := Vertex.regular (some (-27/4))

def weier (a b : ℂ) (v : V) : ℂ :=
  v.1^2*v.2.2 + v.2.1^3 + a*v.2.1*v.2.2^2 + b*v.2.2^3

def A : Option ℂ → ℂ
  | none => 1
  | some t => t

def B : Option ℂ → ℂ
  | none => 0
  | some t => if t = 0 then 1 else t

def Vertex.form : Vertex → V → ℂ
  | .pure => fun v => v.2.2^3
  | .double => fun v => v.1^2*v.2.2
  | .concurrent => fun v => v.1^2*v.2.2 + v.2.2^3
  | .triangle => fun v => v.1*v.2.1*v.2.2
  | .tangent => fun v => v.1^2*v.2.2 + v.2.1*v.2.2^2
  | .secant => fun v => v.1*v.2.1*v.2.2 + v.2.2^3
  | .cusp => weier 0 0
  | .regular t => weier (A t) (B t)

theorem Vertex.nonzero (v : Vertex) : v.form ≠ 0 := by
  intro h
  have hh := congrFun h (1,1,1)
  have hi := congrFun h (0,1,0)
  cases v <;> norm_num [form,weier] at hh hi

def Equivalent (F G : V → ℂ) : Prop :=
  ∃ (L : V ≃ₗ[ℂ] V) (c : ℂ), c ≠ 0 ∧ ∀ v, F (L v) = c*G v

variable {F G J : V → ℂ}

theorem Equivalent.refl (F : V → ℂ) : Equivalent F F :=
  ⟨LinearEquiv.refl _ _,1,one_ne_zero,fun _ ↦ (one_mul _).symm⟩

theorem Equivalent.trans (h : Equivalent F G) (h' : Equivalent G J) :
    Equivalent F J := by
  obtain ⟨L,a,ha,hL⟩ := h
  obtain ⟨M,b,hb,hM⟩ := h'
  refine ⟨M.trans L,a*b,mul_ne_zero ha hb,fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,hL,hM,mul_assoc]

theorem Equivalent.symm (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨L,a,ha,hL⟩ := h
  refine ⟨L.symm,a⁻¹,inv_ne_zero ha,fun v ↦ ?_⟩
  have hv := hL (L.symm v)
  rw [LinearEquiv.apply_symm_apply] at hv
  rw [hv,inv_mul_cancel_left₀ ha]

theorem via {m : V → V} {a : ℂ} (hm : InvertibleMap m)
    (ha : a ≠ 0) (he : ∀ v, F (m v) = a*G v) : Equivalent F G := by
  obtain ⟨L,hL⟩ := hm
  exact ⟨L,a,ha,fun v ↦ by rw [hL,he]⟩

def Listed (F : V → ℂ) : Prop := F = 0 ∨ ∃ v : Vertex, Equivalent F v.form

theorem Equivalent.pull (h : Equivalent F G) (hg : Listed G) : Listed F := by
  rcases hg with rfl | ⟨v,hv⟩
  · left
    obtain ⟨L,a,_,hL⟩ := h
    ext v
    obtain ⟨x,rfl⟩ := L.surjective v
    simp [hL]
  exact .inr ⟨v,h.trans hv⟩

theorem move {m : V → V} (hm : InvertibleMap m)
    (he : ∀ x y z, F (m (x,y,z)) = G (x,y,z)) (hg : Listed G) : Listed F := by
  refine (via hm one_ne_zero (F := F) (G := G) ?_).pull hg
  rintro ⟨x,y,z⟩
  rw [he,one_mul]

end FiniteHilbert.TernaryCubic

noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

theorem diag (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    InvertibleMap (fun v : V ↦ (a*v.1,b*v.2.1,c*v.2.2)) := by
  simpa using Conics.triangular ha hb hc 0 0

theorem swapXY : InvertibleMap (fun v : V ↦ (v.2.1,v.1,v.2.2)) := by
  apply gl
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at *
    exact ⟨h.2.1,h.1,h.2.2⟩

theorem swapXZ : InvertibleMap (fun v : V ↦ (v.2.2,v.2.1,v.1)) := by
  apply gl
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at *
    exact ⟨h.2.2,h.2.1,h.1⟩

theorem swapYZ : InvertibleMap (fun v : V ↦ (v.1,v.2.2,v.2.1)) := by
  apply gl
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at *
    exact ⟨h.1,h.2.2,h.2.1⟩

theorem solvePow (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ, t ≠ 0 ∧ a*t^n = b := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (b/a) hn
  have he : a*t^n = b := by rw [ht,mul_div_cancel₀ _ ha]
  refine ⟨t,?_,he⟩
  rintro rfl
  simp [zero_pow hn.ne',Ne.symm hb] at he

theorem split :
    InvertibleMap (fun v : V ↦ ((v.1+v.2.1)/2,(v.1-v.2.1)/2,v.2.2)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; constructor <;> ring
  · intros; simp [Prod.ext_iff,smul_eq_mul]; constructor <;> ring
  · rintro ⟨x,y,z⟩ h
    simp [Prod.ext_iff] at h ⊢
    obtain ⟨u,v,hz⟩ := h
    exact ⟨by linear_combination u/2+v/2,by linear_combination u/2-v/2,hz⟩

end FiniteHilbert.TernaryCubic
