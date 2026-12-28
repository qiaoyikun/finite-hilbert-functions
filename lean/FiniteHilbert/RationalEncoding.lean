import FiniteHilbert.PiecewiseRational
import FiniteHilbert.EquationGraph
import FiniteHilbert.ExtraCoordinate

/-!
# Piecewise rational coding and decoding of finite fibres

All fields of coefficients are retained. In particular rational
equations for a graph give rational formulas on finitely many pieces.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Codes

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] {k : Subfield ℂ}
  {R : Fibers.Relation ι κ} {f : (ι → ℂ) → κ → ℂ} {S : Set (ι → ℂ)}

theorem rational_map (hc : ConstructibleMap f)
    (h : ∀ σ, Fixes k ∅ σ → ∀ x, f (σ ∘ x) = σ ∘ f x) :
    PiecewiseRational k (fun x ↦ {f x}) := by
  refine DefinedOver.piecewise (Stable.defined ?_ hc) (fun _ ↦ Set.subsingleton_singleton)
  intro σ hσ z hz
  change z ∘ Sum.inr = f (z ∘ Sum.inl) at hz
  change σ ∘ z ∘ Sum.inr = f (σ ∘ z ∘ Sum.inl)
  rw [h σ hσ,hz]

theorem rational_inverse (hc : ConstructibleMap f) (hs : DefinedOver k S)
    (h : ∀ σ, Fixes k ∅ σ → ∀ x, f (σ ∘ x) = σ ∘ f x) (hi : Set.InjOn f S) :
    PiecewiseRational k (fibre S f) := by
  apply DefinedOver.piecewise ((fibre_stable hs.stable h).defined (fibre_graph hs.constructible hc))
  exact fun _ _ hx _ hy ↦ hi hx.1 hy.1 (hx.2.trans hy.2.symm)

theorem equation_rational (h : DefinedOver k (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (q : J → ℕ) : PiecewiseRational k (fun x ↦ {equationList hf q x}) := by
  apply rational_map (equation_graph h.constructible hf q)
  intro σ hσ x
  funext j
  rw [equationList,← equation_map h.stable hf hσ,Polynomial.coeff_map]
  rfl

omit [Fintype ι] [Fintype J] in
theorem packed_twist (h : Stable k ∅ (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (p q : J → ℕ) (σ : ℂ ≃+* ℂ) (hσ : Fixes k ∅ σ) (x : ι → ℂ) :
    packed R hf p q (σ ∘ x) = σ ∘ packed R hf p q x := by
  funext j
  rw [packed,map_fibre h hf hσ,← pack_map,Polynomial.coeff_map]
  exact Polynomial.coeff_map σ.toRingHom _

theorem packed_rational (h : DefinedOver k (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (p q : J → ℕ) : PiecewiseRational k (fun x ↦ {packed R hf p q x}) :=
  rational_map (packed_graph h.constructible hf p q) (packed_twist h.stable hf p q)

end FiniteHilbert.Codes
