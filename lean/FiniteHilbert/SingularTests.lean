import FiniteHilbert.TernaryCut

/-! Tests using the second polar at a singular point. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

def RankOne (F : V → ℂ) :=
  ∀ x u v, diff F x u u * diff F x v v = diff F x u v ^ 2

def Singular (F : V → ℂ) (u : V) := ∀ v, diff F u u v = 0

def Mark (F : V → ℂ) := ∃ u, Singular F u ∧ ∃ v w, diff F u v w ≠ 0

def Pair (F : V → ℂ) :=
  ∃ u v, Singular F u ∧ Singular F v ∧ ∃ w, diff F u v w ≠ 0

theorem RankOne.map (h : RankOne F) (he : Equivalent F G) : RankOne G := by
  obtain ⟨M,t,_,rfl⟩ := he.translate_eq
  intro x u v
  simp only [diff_translate]
  linear_combination t^2*h (M x) (M u) (M v)

theorem Singular.map {c' : V} (h : Singular F c') (L : V ≃ₗ[ℂ] V) (t : ℂ) :
    Singular (translate L t F) (L.symm c') := by
  intro v
  rw [diff_translate,LinearEquiv.apply_symm_apply,h, mul_zero]

theorem Mark.map (h : Mark F) (he : Equivalent F G) : Mark G := by
  obtain ⟨M,t,ht,rfl⟩ := he.translate_eq
  obtain ⟨u,hu,v,w,hn⟩ := h
  refine ⟨_,hu.map M t,M.symm v,M.symm w,?_⟩
  simp only [diff_translate,LinearEquiv.apply_symm_apply]
  exact mul_ne_zero ht hn

theorem Pair.map (h : Pair F) (he : Equivalent F G) : Pair G := by
  obtain ⟨M,t,ht,rfl⟩ := he.translate_eq
  obtain ⟨u,v,hu,hv,w,hn⟩ := h
  refine ⟨_,_,hu.map M t,hv.map M t,M.symm w,?_⟩
  simp only [diff_translate,LinearEquiv.apply_symm_apply]
  exact mul_ne_zero ht hn

end FiniteHilbert.TernaryCubic

/-! The triple line, the doubled line with a transverse line, and three concurrent lines. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem pure_rank : RankOne pure.form := by
  intro x u v
  have hh (a b : V) : diff pure.form x a b = 6*x.2.2*a.2.2*b.2.2 := by
    simp [diff,form]; ring
  simp only [hh]
  ring

theorem double_rank : ¬RankOne double.form := by
  intro h
  have he := h (1,0,0) (1,0,0) (0,0,1)
  norm_num [diff,form] at he

theorem concurrent_rank : ¬RankOne concurrent.form := by
  intro h
  have he := h (1,0,0) (1,0,0) (0,0,1)
  norm_num [diff,form] at he

theorem double_mark : Mark double.form := by
  refine ⟨(0,0,1),?_,(1,0,0),(1,0,0),?_⟩
  · intro v; simp [diff,form]; ring
  norm_num [diff,form]

theorem concurrent_singular {u : V} (h : Singular concurrent.form u) :
    u.1 = 0 ∧ u.2.2 = 0 := by
  have he : 4*u.1*u.2.2 = 0 := by
    rw [← h (1,0,0)]
    simp [diff,form]; ring
  have hf : 2*u.1^2 + 6*u.2.2^2 = 0 := by
    rw [← h (0,0,1)]
    simp [diff,form]; ring
  simp only [mul_eq_zero,show (4:ℂ) ≠ 0 by norm_num,false_or] at he
  rcases he with h₁|h₂
  · rw [h₁] at hf
    exact ⟨h₁,by simpa using hf⟩
  rw [h₂] at hf
  exact ⟨by simpa using hf,h₂⟩

theorem concurrent_mark : ¬Mark concurrent.form := by
  rintro ⟨u,hu,v,w,hn⟩
  obtain ⟨a,b⟩ := concurrent_singular hu
  apply hn
  simp [diff,form,a,b]
  ring

theorem pure_double (h : Equivalent pure.form double.form) : False :=
  double_rank (pure_rank.map h)

theorem pure_concurrent (h : Equivalent pure.form concurrent.form) : False :=
  concurrent_rank (pure_rank.map h)

theorem double_concurrent (h : Equivalent double.form concurrent.form) : False :=
  concurrent_mark (double_mark.map h)

end FiniteHilbert.TernaryCubic

/-! Three different forms have the same nonzero invariant pair up to weights. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem secant_pair : Pair secant.form := by
  refine ⟨(1,0,0),(0,1,0),?_,?_,(0,0,1),?_⟩
  · intro v; simp [diff,form]; ring
  · intro v; simp [diff,form]; ring
  norm_num [diff,form]

theorem nodal_singular {u : V} (h : Singular (crossing 1 1) u) :
    u.2.1 = 0 ∧ u.2.2 = 0 := by
  have h₁ : 2*u.2.1*u.2.2 = 0 := by
    rw [← h (1,0,0)]
    simp [diff,crossing]; ring
  have h₂ : 2*u.1*u.2.2 + 6*u.2.1^2 = 0 := by
    rw [← h (0,1,0)]
    simp [diff,crossing]; ring
  have h₃ : 2*u.1*u.2.1 + 6*u.2.2^2 = 0 := by
    rw [← h (0,0,1)]
    simp [diff,crossing]; ring
  simp only [mul_eq_zero,show (2:ℂ) ≠ 0 by norm_num,false_or] at h₁
  rcases h₁ with a|b
  · rw [a] at h₃
    exact ⟨a,by simpa using h₃⟩
  rw [b] at h₂
  exact ⟨by simpa using h₂,b⟩

theorem node_pair : ¬Pair node.form := by
  intro h
  obtain ⟨u,v,hu,hv,w,hn⟩ := h.map node_equiv.symm
  obtain ⟨a,b⟩ := nodal_singular hu
  obtain ⟨d,e⟩ := nodal_singular hv
  apply hn
  simp [diff,crossing,a,b,d,e]; ring

theorem triangle_hess {F : V → ℂ} (h : Equivalent triangle.form F) :
    ∃ c : ℂ, ∀ x, Hess F x = c*F x := by
  obtain ⟨M,t,ht,rfl⟩ := h.translate_eq
  have hh (x) : Hess triangle.form x = triangle.form x / 12 := by
    rw [show triangle.form = crossing 0 0 by ext; simp [form,crossing],hess_crossing]
    simp [crossing]
  refine ⟨(t*(frame M).det)^2/12,fun x ↦ ?_⟩
  rw [triangle.signature.has.hess,hh,translate]
  ring

theorem triangle_crossing (d : ℂ) (h : Equivalent triangle.form (crossing d 1)) : False := by
  obtain ⟨c,hc⟩ := triangle_hess h
  have h₁ := hc (0,0,1)
  have h₂ := hc (1,1,1)
  have h₃ := hc (0,1,0)
  simp only [hess_crossing,crossing] at h₁ h₂ h₃
  apply one_ne_zero (α := ℂ)
  linear_combination 3*h₂ - 3*h₃ - 6*h₁

theorem triangle_node (h : Equivalent triangle.form node.form) : False :=
  triangle_crossing 1 (h.trans node_equiv.symm)

theorem triangle_secant (h : Equivalent triangle.form secant.form) : False := by
  rw [show secant.form = crossing 0 1 by ext; simp [form,crossing]] at h
  exact triangle_crossing 0 h

theorem secant_node (h : Equivalent secant.form node.form) : False :=
  node_pair (secant_pair.map h)

end FiniteHilbert.TernaryCubic
