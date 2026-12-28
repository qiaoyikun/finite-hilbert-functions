import FiniteHilbert.EliminationOrder
import HilbertModality.AlgebraicSystem
import HilbertModality.Chevalley

/-!
# Constructibility of each individual elimination

Membership in a span of functions is tested with a finite vector
of coefficients. For fixed coefficients in the enlarged affine
space, equality of functions imposes polynomial identities, one
per evaluation. Arbitrary intersections of zero sets are algebraic.
-/

noncomputable section
open HilbertModality Submodule
namespace FiniteHilbert.Uniform

variable {I B T R : Type} [Fintype I] [CommRing R] [Algebra ℂ R]

omit [Fintype I] in
private theorem poly_col [Fintype B] (v : (I → ℂ) → B → R) (e : R →ₐ[ℂ] ℂ)
    (h : ∀ i, PolyOn id (fun x ↦ e (v x i))) (a : B → ℕ) :
    PolyOn id (fun x ↦ e (col (v x) a)) := by
  choose p hp using h
  refine ⟨∏ i, (p i) ^ (a i),fun x ↦ ?_⟩
  simp only [col,map_prod,map_pow,hp]

omit [Fintype I] in
private theorem span_equations {s : Set B} [Fintype s] (a : B) (e : R →ₐ[ℂ] ℂ)
    (v : (I → ℂ) → B → R) (h : ∀ i, PolyOn id (fun x ↦ e (v x i))) :
    AlgebraicSet {z : I ⊕ s → ℂ |
      e (∑ b : s, z (.inr b) • v (z ∘ Sum.inl) b.val) = e (v (z ∘ Sum.inl) a)} := by
  have he (i : B) : PolyOn id (fun z : I ⊕ s → ℂ ↦ e (v (z ∘ Sum.inl) i)) := by
    obtain ⟨p,hp⟩ := h i
    exact (PolyOn.eval (y := fun z : I ⊕ s → ℂ ↦ z ∘ Sum.inl)
      (x := id) (fun _ ↦ PolyOn.coord id _) p).congr fun _ ↦ (hp _).symm
  simp only [map_sum,map_smul,smul_eq_mul]
  exact algebraic_equation (PolyOn.sum (f := fun (z : I ⊕ s → ℂ) (b : s) ↦ z (.inr b) * e (v (z ∘ Sum.inl) b.val))
    fun b ↦ (PolyOn.coord id _).mul (he _)) (he a)

theorem constructible_span {s : Set B} (hs : s.Finite) (a : B)
    (e : T → R →ₐ[ℂ] ℂ) (hi : ∀ x y, (∀ t, e t x = e t y) → x = y)
    (v : (I → ℂ) → B → R) (h : ∀ t i, PolyOn id (fun x ↦ e t (v x i))) :
    ConstructibleSet {x | v x a ∈ span ℂ (v x '' s)} := by
  letI := hs.fintype
  have he : AlgebraicSet {z : I ⊕ s → ℂ |
      ∑ b : s, z (.inr b) • v (z ∘ Sum.inl) b.val = v (z ∘ Sum.inl) a} := by
    convert algebraic_forall (P := fun z : I ⊕ s → ℂ ↦ fun t ↦
      e t (∑ b : s, z (.inr b) • v (z ∘ Sum.inl) b.val) = e t (v (z ∘ Sum.inl) a))
      (fun t ↦ span_equations a (e t) v (h t)) using 1
    ext z
    exact ⟨fun he _ ↦ congrArg _ he,hi _ _⟩
  convert he.constructible.project using 1
  ext x
  change v x a ∈ span ℂ (v x '' s) ↔ ∃ c : s → ℂ, ∑ i, c i • v x i.val = v x a
  rw [← Set.range_restrict,mem_span_range_iff_exists_fun]
  rfl

variable {κ ι : Type} [Fintype κ] [Fintype ι]

theorem constructible_marked (e : T → R →ₐ[ℂ] ℂ)
    (hi : ∀ x y, (∀ t, e t x = e t y) → x = y) (v : (I → ℂ) → κ ⊕ ι → R)
    (h : ∀ t i, PolyOn id (fun x ↦ e t (v x i))) (a : κ ⊕ ι → ℕ) :
    ConstructibleSet {x | Marked (v x) a} :=
  constructible_span (finite_before a) a e hi (fun x ↦ col (v x))
    fun t ↦ poly_col v (e t) (h t)


omit [Fintype I] in
theorem constructible_finite_all {D : Type} {s : Finset D} {P : (I → ℂ) → D → Prop}
    (h : ∀ i ∈ s, ConstructibleSet {x | P x i}) :
    ConstructibleSet {x | ∀ i ∈ s, P x i} := by
  convert constructible_iInter (fun i : s ↦ h i.val i.property) using 1
  ext x
  simp

omit [Fintype I] in
theorem constructible_finite_some {D : Type} {s : Finset D} {P : (I → ℂ) → D → Prop}
    (h : ∀ i ∈ s, ConstructibleSet {x | P x i}) :
    ConstructibleSet {x | ∃ i ∈ s, P x i} := by
  convert constructible_iUnion (fun i : s ↦ h i.val i.property) using 1
  ext x
  simp

end FiniteHilbert.Uniform
