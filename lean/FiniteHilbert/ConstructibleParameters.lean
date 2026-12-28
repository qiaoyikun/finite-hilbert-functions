import HilbertModality.Chevalley
import HilbertModality.OpenCoordinates

/-!
# Constructibility for parametrizations on a principal open
-/
noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Presentation

variable {Ω ι κ : Type} [Fintype ι] [Fintype κ] {x : Ω → ι → ℂ}
  {y : Ω → κ → ℂ} {d : Ω → ℂ}

theorem constructible_range (hx : ConstructibleSet (Set.range x))
    (hy : ∀ i, PolyOn x (fun t ↦ y t i)) : ConstructibleSet (Set.range y) := by
  choose p hp using hy
  let f (v : ι → ℂ) (i : κ) := eval v (p i)
  have he : y = f ∘ x := funext fun t ↦ funext fun i ↦ hp i t
  rw [he, Set.range_comp]
  exact hx.image fun i ↦ ⟨_,fun _ ↦ rfl⟩

theorem constructible_inv (hx : ConstructibleSet (Set.range x)) (hd : PolyOn x d) :
    ConstructibleSet (Set.range fun t : {s // d s ≠ 0} ↦ invertCoord x d t.val) := by
  obtain ⟨p,hp⟩ := hd
  let f (w : ι ⊕ Unit → ℂ) := w ∘ Sum.inl
  have hf (i : ι) : PolyOn id (fun w ↦ f w i) := PolyOn.coord id _
  convert (hx.preimage hf).inter (constructible_eq
    ((PolyOn.eval hf p).mul (PolyOn.coord id (.inr ()))) (PolyOn.const id 1)) using 1
  ext w
  constructor
  · rintro ⟨⟨s,hs⟩,rfl⟩
    exact ⟨⟨s,rfl⟩,show eval (x s) p * (d s)⁻¹ = 1 by rw [← hp,mul_inv_cancel₀ hs]⟩
  rintro ⟨⟨s,hs⟩,he⟩
  change eval (f w) p * w (.inr ()) = 1 at he
  rw [← show x s = f w from hs,← hp] at he
  refine ⟨⟨s,left_ne_zero_of_mul_eq_one he⟩,funext ?_⟩
  rintro (i|⟨⟩)
  · exact congrFun hs i
  exact inv_eq_of_mul_eq_one_right he

end FiniteHilbert.Presentation
