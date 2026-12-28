import FiniteHilbert.PlaneClassification

/-! The differential criterion for smoothness, including the two coordinate parameters. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

open Vertex

def Smooth (F : V → ℂ) := ∀ x, Singular F x → x = 0

theorem Smooth.map (h : Smooth F) (he : Equivalent F G) : Smooth G := by
  obtain ⟨M,t,_,rfl⟩ := he.symm.translate_eq
  intro u hu
  exact M.symm.map_eq_zero_iff.mp (h _ (hu.map _ _))

theorem derivatives (a b : ℂ) {u : V} (h : Singular (weier a b) u) :
    u.1*u.2.2 = 0 ∧ 3*u.2.1^2+a*u.2.2^2 = 0 ∧
    u.1^2+2*a*u.2.1*u.2.2+3*b*u.2.2^2 = 0 := by
  have h₁ := h (1,0,0)
  have h₂ := h (0,1,0)
  have h₃ := h (0,0,1)
  simp [diff,weier] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁/4,by linear_combination h₂/2,
    by linear_combination h₃/2⟩

theorem discriminant (a b : ℂ) {u : V} (h : Singular (weier a b) u) (hu : u ≠ 0) :
    4*a^3 + 27*b^2 = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := derivatives a b h
  have hz : u.2.2 ≠ 0 := by
    intro h
    rw [h] at h₂ h₃
    have hy : u.2.1 = 0 := by simpa using h₂
    have hx : u.1 = 0 := by simpa using h₃
    exact hu (by simp [Prod.ext_iff,hx,hy,h])
  have hx := (mul_eq_zero.mp h₁).resolve_right hz
  rw [hx] at h₃
  have hh : b*u.2.2^3 = 2*u.2.1^3 := by
    linear_combination u.2.2/3*h₃ - 2*u.2.1/3*h₂
  have he : a*u.2.2^2 = -3*u.2.1^2 := by linear_combination h₂
  apply mul_right_cancel₀ (pow_ne_zero 6 hz)
  calc
    _ = 4*(a*u.2.2^2)^3 + 27*(b*u.2.2^3)^2 := by ring
    _ = _ := by rw [he,hh]; ring

theorem regular_smooth {t : Option ℂ} (ht : t ≠ nodal) : Smooth (regular t).form := by
  intro u hu
  by_contra hn
  have h := discriminant (A t) (B t) hu hn
  have hb : B t ≠ 0 := by
    intro he
    have ha : A t = 0 := by rw [he] at h; simpa using h
    exact (AB_ne t).elim (· ha) (· he)
  apply ht
  rw [← parameter_spec t,parameter,if_neg hb,nodal,Option.some.injEq,div_eq_iff (pow_ne_zero 2 hb)]
  linear_combination h/4

theorem node_singular : ¬ Smooth node.form := by
  intro h
  have hz := (h.map node_equiv.symm) (1,0,0) (by intro v; simp [crossing,diff]; ring)
  norm_num [Prod.ext_iff] at hz

theorem smooth_iff (v : Vertex) :
    Smooth v.form ↔ ∃ t, v = regular t ∧ t ≠ nodal := by
  constructor
  · intro h
    cases v with
    | regular t =>
      refine ⟨t,rfl,?_⟩
      rintro rfl
      exact node_singular h
    | cusp =>
      have hz := h (0,0,1) (by intro w; simp [form,diff,weier]; ring)
      norm_num [Prod.ext_iff] at hz
    | _ =>
      have hz := h (0,1,0) (by intro w; simp [form,diff] <;> ring)
      norm_num [Prod.ext_iff] at hz
  rintro ⟨t,rfl,ht⟩
  exact regular_smooth ht

end FiniteHilbert.TernaryCubic

/-! The eight singular labels and the one-parameter smooth locus. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

open scoped Classical
open Vertex

def singularSet : Finset Vertex :=
  {.pure,.double,.concurrent,.triangle,.tangent,.secant,.cusp,node}

theorem singularSet_card : singularSet.card = 8 := by
  simp [singularSet,node]

theorem mem_singularSet (v : Vertex) : v ∈ singularSet ↔ ¬Smooth v.form := by
  rw [smooth_iff]
  cases v <;> simp [singularSet, node,nodal]

theorem eight_singular : Nat.card {v : Vertex // ¬Smooth v.form} = 8 := by
  have h : {v : Vertex | ¬Smooth v.form} = (singularSet : Set Vertex) :=
    Set.ext (fun v ↦ (mem_singularSet v).symm)
  change Nat.card ↥({v : Vertex | ¬Smooth v.form}) = _
  rw [h]
  change Nat.card ↥singularSet = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,singularSet_card]

def smoothLabels : {t : Option ℂ // t ≠ nodal} ≃ {v : Vertex // Smooth v.form} :=
  Equiv.ofBijective (fun t ↦ ⟨regular t.val,regular_smooth t.property⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (regular.inj (congrArg Subtype.val h))
    · rintro ⟨v,hv⟩
      obtain ⟨t,rfl,ht⟩ := (smooth_iff v).mp hv
      exact ⟨⟨t,ht⟩,rfl⟩)

end FiniteHilbert.TernaryCubic
