import FiniteHilbert.BinaryExpand
import FiniteHilbert.BinaryInputs
import FiniteHilbert.BinaryCompare

/-!
# The monic parameters of a split list label the same two vertices
-/

open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms

variable {K : Type*} [Field K] {L : HF} {d : ℕ}

def splitParameters (u : Fin d → K) : ℕ → K :=
  let p := expandFactors (List.ofFn u)
  fun i ↦ p.getD (d-i) 0 / d.choose i

theorem splitParameters_eq (ι : K →+* ℂ) (u : Fin (deg L) → K) :
    ι ∘ splitParameters u = binomialCoordinates L (affine L (ι ∘ u)) := by
  funext i
  rw [splitParameters,Function.comp_apply,map_div₀,expand_affine ι u,map_natCast]
  rfl

theorem split_map (g : Shape (two L) 1)
    (hg : ∀ u, fiberDimension (algebra g u) = min 3 (distinct u))
    (he : deg L = d) (ι : K →+* ℂ) (u : Fin d → K) :
    g.point (monic_ne L (ι ∘ splitParameters u)) =
      (cast (congrArg (Diagram (two L)) he) (fromShape g hg)).vertex ι u := by
  subst d
  change _ = g.point (affine_ne (ι ∘ u))
  congr 1
  rw [splitParameters_eq ι (L := L),monic_affine]

theorem split_vertices (hd : 2 ≤ d) (ι : K →+* ℂ) (u : Fin d → K) :
    atRelation hd (ι ∘ splitParameters u) = (relationDiagram hd).vertex ι u ∧
    atOutput hd (ι ∘ splitParameters u) = (outputDiagram hd).vertex ι u := by
  have he : atRelation hd (ι ∘ splitParameters u) = (relationDiagram hd).vertex ι u :=
    split_map (single hd) (fiber_algebra hd) (deg_suffix hd) ι u
  exact ⟨he,congrArg (duality hd).dual he⟩

end FiniteHilbert.BinaryForms
