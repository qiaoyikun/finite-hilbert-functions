import FiniteHilbert.PlaneClasses
import FiniteHilbert.TerminalSlice

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

variable {z w : W relH} {u v : Vertex} {F G : V → ℂ}

variable {Ω ι : Type} {c : Ω → ι → ℂ} {f : Ω → V → ℂ}

theorem poly_hess (h : ∀ x, PolyOn c (fun a ↦ f a x)) (x : V) :
    PolyOn c (fun a ↦ Hess (f a) x) := by
  simp only [Hess,div_eq_mul_inv]
  refine PolyOn.mul (PolyOn.det ?_) (.const _ _)
  intro i j
  exact (((((((h _).sub (h _)).sub (h _)).sub (h _)).add (h _)).add (h _)).add (h _))

theorem poly_pencil (h : ∀ x, PolyOn c (fun a ↦ f a x)) (s : ℂ) (x : V) :
    PolyOn c (fun a ↦ pencil (f a) s x) :=
  (h x).add ((PolyOn.const c s).mul (poly_hess h x))

theorem poly_I (h : ∀ x, PolyOn c (fun a ↦ f a x)) (x : V) :
    PolyOn c (fun a ↦ readI (f a) x) := by
  have p (s : ℂ) := poly_hess (poly_pencil h s) x
  simp only [readI,div_eq_mul_inv]
  exact (((p 2).sub (p (-2))).sub
    ((PolyOn.const c 8).mul ((p 1).sub (p (-1))))).mul (.const _ _)

theorem poly_J (h : ∀ x, PolyOn c (fun a ↦ f a x)) (x : V) :
    PolyOn c (fun a ↦ readJ (f a) x) := by
  have p (s : ℂ) := poly_hess (poly_pencil h s) x
  have q := poly_hess h x
  simp only [readJ,div_eq_mul_inv]
  exact ((((PolyOn.const c 2).mul (poly_I h x)).mul q).sub
    ((h x).mul (((p 1).add (p (-1))).sub ((PolyOn.const c 2).mul q)))).mul (.const _ _)

theorem specialize_poly {f : (V → ℂ) → ℂ} (hle : algebra v ≤ algebra u)
    (hp : PolyOn id f) (hf : ∀ F, Equivalent u.form F → f F = 0) : f v.form = 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp v.nonzero
  change v.form x ≠ 0 at hx
  let X := fun y : V ↦ sample (H := relH) (Conics.coords.symm y)
  have hz : ((v.form x)⁻¹ • X x) v.relation = 1 := by
    change (v.form x)⁻¹ * evaluate v.relation x = 1
    rw [v.eval_relation,inv_mul_cancel₀ hx]
  obtain ⟨p,hp⟩ := hp
  rw [← v.eval_relation,hp]
  apply relShape.line_test hz hle X p
  intro z hz h
  change MvPolynomial.eval (id (evaluate z)) p = 0
  rw [← hp]
  exact hf _ ((class_iff _ u).mp h).symm

theorem limit_cut (hle : algebra v ≤ algebra u) : Cut v.form u.key := by
  have ha (F) (h : Equivalent u.form F) : Cut F u.key := Vertex.cut h
  have h (x : V) : PolyOn (id : (V → ℂ) → V → ℂ) (fun f ↦ f x) := PolyOn.coord _ x
  rcases he : u.key with _|(_|t) <;> simp only [he,Cut] at ha ⊢
  · exact fun x ↦ ⟨specialize_poly hle (poly_I h x) (fun F hf ↦ (ha F hf x).1),
      specialize_poly hle (poly_J h x) (fun F hf ↦ (ha F hf x).2)⟩
  · exact fun x ↦ specialize_poly hle (poly_J h x) (fun F hf ↦ ha F hf x)
  intro x
  exact sub_eq_zero.mp (specialize_poly hle (((h x).mul ((poly_I h x).pow 3)).sub
    ((PolyOn.const _ t).mul ((poly_J h x).pow 2))) (fun F hf ↦ sub_eq_zero.mpr (ha F hf x)))

theorem specialization_key (hle : algebra v ≤ algebra u) : v.key = none ∨ v.key = u.key :=
  Vertex.specialize (limit_cut hle)

end FiniteHilbert.TernaryCubic
