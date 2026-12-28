import FiniteHilbert.RelativeSymmetric

/-! Joint closure and one equation separating all orderings of a fiber. -/
noncomputable section
open MvPolynomial Equiv
namespace FiniteHilbert.BinaryForms.Relative

variable {R k : Type*} [CommRing R] [Field k] {d : ℕ}
variable {Ω : Type*} {f : Ω → R →+* k} {S : Set (Ω × (Fin d → k))} {b : Ω} {x : Fin d → k}

def Joint (f : Ω → R →+* k) (S : Set (Ω × (Fin d → k))) (b : Ω) (x : Fin d → k) : Prop :=
  ∀ p : MvPolynomial (Fin d) R,
    (∀ a y, (a,y) ∈ S → eval₂Hom (f a) y p = 0) → eval₂Hom (f b) x p = 0

theorem separate (hb : Function.Surjective (f b))
    (h : ∀ σ : Perm (Fin d), ¬ Joint f S b (x ∘ σ)) :
    ∃ p : MvPolynomial (Fin d) R, (∀ a y, (a,y) ∈ S → eval₂Hom (f a) y p = 0) ∧
      ∀ σ : Perm (Fin d), eval₂Hom (f b) (x ∘ σ) p = 1 := by
  classical
  unfold Joint at h
  push_neg at h
  choose p hp hn using h
  choose c hc using fun σ : Perm (Fin d) ↦ hb (eval₂Hom (f b) (x ∘ σ) (p σ))⁻¹
  let g (σ : Perm (Fin d)) := 1 - C (c σ) * p σ
  refine ⟨1 - ∏ σ, g σ, fun a y hy ↦ ?_, fun σ ↦ ?_⟩
  · rw [map_sub,map_one,map_prod]
    simp only [g,map_sub,map_one,map_mul,hp _ a y hy,mul_zero,sub_zero,
      Finset.prod_const_one,sub_self]
  have he : eval₂Hom (f b) (x ∘ σ) (g σ) = 0 := by
    unfold g
    rw [map_sub,map_one,map_mul,eval₂Hom_C,hc,inv_mul_cancel₀ (hn σ),
      sub_self]
  rw [map_sub,map_one,map_prod,Finset.prod_eq_zero (Finset.mem_univ σ) he,sub_zero]

end FiniteHilbert.BinaryForms.Relative
