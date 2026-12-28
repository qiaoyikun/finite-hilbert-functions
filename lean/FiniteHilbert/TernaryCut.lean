import FiniteHilbert.HessianPencil

/-! Reading the invariant of the singular members and of the smooth family. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open scoped Classical
open Vertex

def nodal : Option ℂ := some (-27/4)

def Vertex.weights : Vertex → ℂ × ℂ
  | .triangle | .secant => (-1/48,-1/864)
  | .regular t => (A t,B t)
  | _ => (0,0)

def Vertex.key : Vertex → Option (Option ℂ)
  | .triangle | .secant => some nodal
  | .regular t => some t
  | _ => none

theorem Vertex.signature (v : Vertex) : Signature v.form v.weights.1 v.weights.2 := by
  cases v with
  | pure =>
    rw [show pure.form = thin 0 0 1 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | double =>
    rw [show double.form = thin 1 0 0 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | concurrent =>
    rw [show concurrent.form = thin 1 0 1 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | triangle =>
    rw [show triangle.form = crossing 0 0 by ext; simp [form,crossing]]
    exact signature_crossing _ _
  | tangent =>
    rw [show tangent.form = thin 1 1 0 by ext; simp [form,thin]]
    exact signature_thin _ _ _
  | secant =>
    rw [show secant.form = crossing 0 1 by ext; simp [form,crossing]]
    exact signature_crossing _ _
  | cusp => exact signature_weier _ _
  | regular _ => exact signature_weier _ _

def keyOf (i j : ℂ) : Option (Option ℂ) :=
  if i = 0 ∧ j = 0 then none else some (parameter i j)

theorem Vertex.read_key (v : Vertex) : keyOf v.weights.1 v.weights.2 = v.key := by
  cases v with
  | regular t =>
    have h : ¬(A t = 0 ∧ B t = 0) := by
      rintro ⟨a,b⟩
      exact (AB_ne t).elim (· a) (· b)
    simp [keyOf,weights,h,key,parameter_spec]
  | _ => norm_num [keyOf,weights,key,parameter,nodal]

theorem keyOf_scale (i j : ℂ) (hc : c ≠ 0) : keyOf (i*c^4) (j*c^6) = keyOf i j := by
  simp [keyOf,parameter,hc,show (i*c^4)^3/(j*c^6)^2 = i^3/j^2 by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    exact mul_div_mul_right _ _ (pow_ne_zero 12 hc)]

theorem same_key {u v : Vertex} (he : Equivalent u.form v.form) : u.key = v.key := by
  obtain ⟨r,hr,h⟩ := u.signature.orbit he
  obtain ⟨h₁,h₂⟩ := h.unique v.signature.values v.nonzero
  rw [← u.read_key,← v.read_key,← h₁,← h₂,keyOf_scale _ _ hr]

end FiniteHilbert.TernaryCubic

/-! Polynomial conditions for avoiding a false specialization. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open scoped Classical

def Cut (F : V → ℂ) : Option (Option ℂ) → Prop
  | none => ∀ x, readI F x = 0 ∧ readJ F x = 0
  | some none => ∀ x, readJ F x = 0
  | some (some t) => ∀ x, F x * (readI F x)^3 = t * (readJ F x)^2

theorem Values.cut (h : Values F i j) : Cut F (keyOf i j) := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i
      simp [Cut,keyOf,fun x ↦ h x |>.1,fun x ↦ h x |>.2]
    simp [Cut,keyOf,hi,parameter,fun x ↦ h x |>.2]
  rw [keyOf,if_neg (fun he ↦ hj he.2),parameter,if_neg hj,Cut]
  intro x
  rw [(h x).1,(h x).2]
  field_simp
  ring

theorem Vertex.cut {v : Vertex} (he : Equivalent v.form F) : Cut F v.key := by
  obtain ⟨r,hr,h⟩ := v.signature.orbit he
  rw [← v.read_key,← keyOf_scale _ _ hr]
  exact h.cut

theorem Values.specialize (h : Values F i j) (hne : F ≠ 0)
    {k : Option (Option ℂ)} (hc : Cut F k) : keyOf i j = none ∨ keyOf i j = k := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  change F x ≠ 0 at hx
  by_cases hz : i = 0 ∧ j = 0
  · left; simp [keyOf,hz]
  right
  rw [keyOf,if_neg hz]
  rcases k with _ | (_ | t)
  · have h₁ := (hc x).1
    have h₂ := (hc x).2
    rw [(h x).1,mul_eq_zero] at h₁
    rw [(h x).2,mul_eq_zero] at h₂
    exact (hz ⟨h₁.resolve_right hx,h₂.resolve_right (pow_ne_zero 2 hx)⟩).elim
  · have he := hc x
    rw [(h x).2,mul_eq_zero] at he
    rw [parameter,if_pos (he.resolve_right (pow_ne_zero 2 hx))]
  have he := hc x
  rw [(h x).1,(h x).2] at he
  have h₁ : i^3 = t*j^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hx)
    linear_combination he
  have hj : j ≠ 0 := by
    rintro rfl
    have hi : i = 0 := by simpa using h₁
    exact hz ⟨hi,rfl⟩
  rw [parameter,if_neg hj,h₁,mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]

theorem Vertex.specialize {v : Vertex} {k : Option (Option ℂ)}
    (hc : Cut v.form k) : v.key = none ∨ v.key = k := by
  rw [← v.read_key]
  exact v.signature.values.specialize v.nonzero hc

end FiniteHilbert.TernaryCubic
