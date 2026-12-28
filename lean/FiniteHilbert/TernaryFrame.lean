import FiniteHilbert.TernaryVertices

/-! Coordinates for changes of frame and finite differences. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def base : Fin 3 → V := ![(1,0,0),(0,1,0),(0,0,1)]

def components (u : V) : Vec 3 := ![u.1,u.2.1,u.2.2]

def frame (L : V ≃ₗ[ℂ] V) : Mat := Matrix.of fun i j ↦ components (L (base j)) i

theorem frame_apply (L : V ≃ₗ[ℂ] V) (v : V) (i : Fin 3) :
    ∑ j, frame L i j * components v j = components (L v) i := by
  have he : L v = v.1 • L (base 0) + v.2.1 • L (base 1) + v.2.2 • L (base 2) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    simp [base]
  rw [he]
  fin_cases i <;> simp [frame,components,Fin.sum_univ_three,smul_eq_mul,mul_comm]

theorem frame_det (L : V ≃ₗ[ℂ] V) : (frame L).det ≠ 0 := by
  have he : frame L * frame L.symm = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k, frame L i k * components (L.symm (base j)) k) = _
    rw [frame_apply,LinearEquiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> simp [components,base,Matrix.one_apply]
  intro h
  have he' := congrArg Matrix.det he
  simp [Matrix.det_mul,h] at he'

def translate (L : V ≃ₗ[ℂ] V) (c : ℂ) (F : V → ℂ) : V → ℂ := fun v => c*F (L v)

theorem Equivalent.translate_eq (h : Equivalent F G) :
    ∃ (L : V ≃ₗ[ℂ] V) (c : ℂ), c ≠ 0 ∧ G = translate L c F := by
  obtain ⟨M,t,ht,hM⟩ := h.symm
  exact ⟨M.symm,t,ht,funext fun x ↦ by simp [translate,← hM]⟩

def diff (F : V → ℂ) (x u v : V) : ℂ :=
  F (x+u+v) - F (x+u) - F (x+v) - F (u+v) + F x + F u + F v

theorem diff_translate (L : V ≃ₗ[ℂ] V) (c : ℂ) (F : V → ℂ) (x u v : V) :
    diff (translate L c F) x u v = c*diff F (L x) (L u) (L v) := by
  simp only [diff,translate,map_add]
  ring

end FiniteHilbert.TernaryCubic

/-! The scaled Hessian determinant used in the plane cubic pencil. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

def jet (F : V → ℂ) (x : V) : Mat :=
  Matrix.of fun i j ↦ diff F x (base i) (base j)

def HasJet (F : V → ℂ) : Prop :=
  ∀ x u v, diff F x u v =
    ∑ i, components u i * ∑ j, jet F x i j * components v j

theorem HasJet.transform (h : HasJet F) (L : V ≃ₗ[ℂ] V) (c : ℂ) (x : V) :
    jet (translate L c F) x = c • ((frame L).transpose * (jet F (L x) * frame L)) := by
  ext i j
  change diff _ _ _ _ = _
  rw [diff_translate,h]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,frame,
    Matrix.of_apply]

def Hess (F : V → ℂ) (x : V) := (jet F x).det / 24

theorem HasJet.hess (h : HasJet F) (L : V ≃ₗ[ℂ] V) (c : ℂ) (x : V) :
    Hess (translate L c F) x = c^3*(frame L).det^2*Hess F (L x) := by
  rw [Hess,h.transform,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose,Hess]
  ring

theorem HasJet.equivalent (h : HasJet F) (he : Equivalent F G) :
    Equivalent (Hess F) (Hess G) := by
  obtain ⟨L,c,hc,rfl⟩ := he.translate_eq
  have hn := mul_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero 2 (frame_det L))
  refine Equivalent.symm ⟨L.symm,_,hn,?_⟩
  intro x
  rw [h.hess,LinearEquiv.apply_symm_apply]

def pencil (F : V → ℂ) (s : ℂ) (x : V) := F x + s*Hess F x

theorem HasJet.translate_pencil (h : HasJet F) (L : V ≃ₗ[ℂ] V) (c s : ℂ) :
    pencil (translate L c F) s =
      translate L c (pencil F (s*(c*(frame L).det)^2)) := by
  ext x
  rw [pencil,h.hess]
  simp only [translate,pencil]
  ring

end FiniteHilbert.TernaryCubic

/-! Seven monomials suffice for the Hessian pencils of the listed cubics. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable (r a b d e f g : ℂ)

def packet (x : V) : ℂ :=
  r*x.1^2*x.2.1 + a*x.1^2*x.2.2 + b*x.1*x.2.1*x.2.2 +
  d*x.2.1^3 + e*x.2.1^2*x.2.2 + f*x.2.1*x.2.2^2 + g*x.2.2^3

def entries (x : V) : Mat :=
  let (X,Y,Z) := x
  !![2*r*Y+2*a*Z, 2*r*X+b*Z, 2*a*X+b*Y;
     2*r*X+b*Z, 6*d*Y+2*e*Z, b*X+2*e*Y+2*f*Z;
     2*a*X+b*Y, b*X+2*e*Y+2*f*Z, 2*f*Y+6*g*Z]

set_option maxHeartbeats 1200000 in
theorem diff_packet (x u v : V) :
    diff (packet r a b d e f g) x u v =
      ∑ i, components u i * ∑ j, entries r a b d e f g x i j * components v j := by
  simp [diff,packet,Fin.sum_univ_three,entries,components]
  ring

theorem jet_packet (x : V) :
    jet (packet r a b d e f g) x = entries r a b d e f g x := by
  ext i j
  simp only [jet,Matrix.of_apply,diff_packet]
  fin_cases i <;> fin_cases j <;> simp [base,components,Fin.sum_univ_three]

theorem has_packet : HasJet (packet r a b d e f g) := by
  intro x u v
  simp only [diff_packet,jet_packet]

end FiniteHilbert.TernaryCubic
