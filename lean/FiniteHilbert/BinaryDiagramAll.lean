import FiniteHilbert.BinaryModality

/-!
# One root description for the two binary Hilbert functions

The parameter d is the actual degree on both sides. All statements
are on isomorphism classes of algebras, using their original order.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

structure Diagram (H : HF) (d : ℕ) where
  map : Vec d → Classes H
  onto : Function.Surjective map
  same : ∀ u v, map u = map v ↔ ∃ σ : Equiv.Perm (Fin d), v ∘ σ ∈ images u
  order : ∀ u v, map v ≤ map u ↔
    map u = map v ∨ distinct v = 1 ∨ distinct v = 2 ∧ Overlap u v
  arrow : ∀ u v, Arrow (map u) (map v) ↔
    (distinct u = 2 ∧ distinct v = 1) ∨
    (3 ≤ distinct u ∧ distinct v = 2 ∧ Overlap u v)
  maximal : ∀ u, IsMax (map u) ↔ min 3 (distinct u) = min 3 d
  dim : ∀ u, fiberDimension (map u) = min 3 (distinct u)
  chains : ∀ s : Flag (Classes H), (s : Set (Classes H)).ncard = min 3 d

variable {H K : HF} {d : ℕ}

def fromShape {L : HF} (h : Shape (two L) 1)
    (hd : ∀ u, fiberDimension (algebra h u) = min 3 (distinct u)) :
    Diagram (two L) (deg L) where
  map := algebra h
  onto := algebra_surjective h
  same _ _ := algebra_eq h
  order _ _ := le_counts h
  arrow _ _ := covers h
  maximal _ := maximal_iff h
  dim := hd
  chains := flag_size h

def Diagram.transport (D : Diagram H d) (e : Classes H ≃o Classes K)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) : Diagram K d where
  map := e ∘ D.map
  onto := e.surjective.comp D.onto
  same u v := e.injective.eq_iff.trans (D.same u v)
  order u v := by
    simp only [Function.comp_apply,OrderIso.le_iff_le,e.injective.eq_iff]
    exact D.order u v
  arrow u v := (apply_covBy_apply_iff e).trans (D.arrow u v)
  maximal u := e.isMax_apply.trans (D.maximal u)
  dim u := (he _).trans (D.dim u)
  chains s := by
    have hs := D.chains (Flag.map e.symm s)
    rwa [Flag.coe_map,Set.ncard_image_of_injective _ e.symm.injective] at hs

def relationDiagram (hd : 2 ≤ d) : Diagram (relations d) d :=
  cast (congrArg (Diagram (relations d)) (deg_suffix hd))
    (fromShape (single hd) (fiber_algebra hd))

def outputDiagram (hd : 2 ≤ d) : Diagram (outputs d) d :=
  (relationDiagram hd).transport (duality hd).orderIso (duality hd).fiber_eq

theorem output_vertex (hd : 2 ≤ d) (u : Vec d) :
    (outputDiagram hd).map u = (duality hd).dual ((relationDiagram hd).map u) := rfl

end FiniteHilbert.BinaryForms
