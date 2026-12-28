import FiniteHilbert.TernaryList
import FiniteHilbert.SingularTests

/-! Hessian descent inside the zero fiber of both invariants. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem Equivalent.zero (h : Equivalent F G) (hz : F = 0) : G = 0 := by
  obtain ⟨M,t,_,rfl⟩ := h.translate_eq
  ext x; simp [translate,hz]

theorem hess_tangent : Equivalent (Hess tangent.form) pure.form := by
  refine ⟨LinearEquiv.refl _ _, -1/3,by norm_num,fun x ↦ ?_⟩
  rw [show tangent.form = thin 1 1 0 by ext; simp [form,thin],hess_thin]
  simp [form]

theorem hess_cusp : Equivalent (Hess cusp.form) double.form := by
  apply via swapYZ (neg_ne_zero.mpr one_ne_zero)
  intro x
  rw [show cusp.form = weier 0 0 from rfl,hess_weier]
  simp [form]

theorem tangent_cusp (he : Equivalent tangent.form cusp.form) : False :=
  pure_double (hess_tangent.symm.trans
    ((tangent.signature.has.equivalent he).trans hess_cusp))

def Cone (v : Vertex) := v = pure ∨ v = double ∨ v = concurrent

theorem Cone.hess {v : Vertex} (h : Cone v) : Hess v.form = 0 := by
  rcases h with rfl|rfl|rfl
  · rw [show pure.form = thin 0 0 1 by ext; simp [form,thin]]
    ext; simp [hess_thin]
  · rw [show double.form = thin 1 0 0 by ext; simp [form,thin]]
    ext; simp [hess_thin]
  rw [show concurrent.form = thin 1 0 1 by ext; simp [form,thin]]
  ext; simp [hess_thin]

theorem Cone.separate {u v : Vertex} (hu : Cone u) (hv : Cone v)
    (he : Equivalent u.form v.form) : u = v := by
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  all_goals
    first | rfl | exact (pure_double he).elim | exact (pure_double he.symm).elim
          | exact (pure_concurrent he).elim | exact (pure_concurrent he.symm).elim
          | exact (double_concurrent he).elim | exact (double_concurrent he.symm).elim

theorem null_cases {u : Vertex} (hu : u.key = none) :
    Cone u ∨ u = tangent ∨ u = cusp := by
  cases u <;> simp_all [key,Cone]

theorem Cone.recognize {u v : Vertex} (hu : Cone u) (hv : v.key = none)
    (he : Equivalent u.form v.form) : u = v := by
  have hh := (u.signature.has.equivalent he).zero hu.hess
  rcases null_cases hv with h|rfl|rfl
  · exact hu.separate h he
  · exact (pure.nonzero (hess_tangent.zero hh)).elim
  exact (double.nonzero (hess_cusp.zero hh)).elim

theorem null_separate {u v : Vertex} (hu : u.key = none) (hv : v.key = none)
    (he : Equivalent u.form v.form) : u = v := by
  rcases null_cases hu with h|rfl|rfl
  · exact h.recognize hv he
  · rcases null_cases hv with h|rfl|rfl
    · exact (h.recognize hu he.symm).symm
    · rfl
    exact (tangent_cusp he).elim
  rcases null_cases hv with h|rfl|rfl
  · exact (h.recognize hu he.symm).symm
  · exact (tangent_cusp he.symm).elim
  rfl

end FiniteHilbert.TernaryCubic

/-! The complete projective classification of nonzero ternary cubics. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

theorem nodal_cases {u : Vertex} (hu : u.key = some nodal) :
    u = triangle ∨ u = secant ∨ u = node := by
  cases u <;> simp_all [key,node,nodal]

theorem nodal_separate {u v : Vertex} (hu : u.key = some nodal) (hv : v.key = some nodal)
    (he : Equivalent u.form v.form) : u = v := by
  rcases nodal_cases hu with rfl|rfl|rfl <;> rcases nodal_cases hv with rfl|rfl|rfl
  all_goals
    first | rfl | exact (triangle_secant he).elim | exact (triangle_secant he.symm).elim
          | exact (triangle_node he).elim | exact (triangle_node he.symm).elim
          | exact (secant_node he).elim | exact (secant_node he.symm).elim

theorem off_nodal {v : Vertex} {t : Option ℂ} (ht : t ≠ nodal) (hv : v.key = some t) :
    v = regular t := by
  cases v <;> simp_all [key,Ne.symm ht]

theorem separate {u v : Vertex} (he : Equivalent u.form v.form) : u = v := by
  have h := same_key he
  cases hv : v.key with
  | none => exact null_separate (h.trans hv) hv he
  | some t =>
    by_cases ht : t = nodal
    · subst t; exact nodal_separate (h.trans hv) hv he
    exact (off_nodal ht (h.trans hv)).trans (off_nodal ht hv).symm

def Describes (S : PlaneCubic.Sym 3) (v : Vertex) : Prop :=
  ∃ (G : V ≃ₗ[ℂ] Vec 3) (c : ℂ), c ≠ 0 ∧ ∀ x, S.T (G x) (G x) (G x) = c*v.form x

theorem unique_normal_form (S : PlaneCubic.Sym 3) (hn : ∃ x, S.T x x x ≠ 0) :
    ∃! v : Vertex, Describes S v := by
  obtain ⟨v,G,c,hc,hG⟩ := normal_form S hn
  refine ⟨v,⟨G,c,hc,hG⟩,?_⟩
  rintro u ⟨L,t,ht,hL⟩
  apply separate
  refine ⟨G.trans L.symm,c/t,div_ne_zero hc ht,fun x ↦ ?_⟩
  have hh := hL (L.symm (G x))
  rw [LinearEquiv.apply_symm_apply,hG] at hh
  rw [LinearEquiv.trans_apply,div_mul_eq_mul_div,eq_div_iff ht,mul_comm]
  exact hh.symm

end FiniteHilbert.TernaryCubic
