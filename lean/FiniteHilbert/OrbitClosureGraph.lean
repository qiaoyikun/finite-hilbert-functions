import FiniteHilbert.UniformPatches
import FiniteHilbert.Orbit
import HilbertModality.FamilyComparison

/-!
# The Zariski closure of a varying orbit

Transport by each fixed basis change is linear on the entire tensor
space. The closure below is taken in the second variable only.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Uniform

variable {d : ℕ}

def lawEquiv (d : ℕ) : Law d ≃ₗ[ℂ] (LawIndex d → ℂ) where
  toFun := lawCoordinates
  invFun := lawOfCoordinates
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := lawOfCoordinates_lawCoordinates
  right_inv := lawCoordinates_lawOfCoordinates

def change (d : ℕ) : Maps (Vec d ≃ₗ[ℂ] Vec d) (LawIndex d) (LawIndex d) :=
  fun g ↦ (((lawEquiv d).symm.trans (g.arrowCongr (g.arrowCongr g))).trans (lawEquiv d)).toLinearMap

theorem change_range (x : LawIndex d → ℂ) :
    Set.range (fun g ↦ change d g x) = lawCoordinates '' lawOrbit (lawOfCoordinates x) := by
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,transport_mem g (lawOfCoordinates x),rfl⟩
  rintro ⟨b,⟨g,hg⟩,rfl⟩
  refine ⟨g,?_⟩
  change lawCoordinates (transport g (lawOfCoordinates x)) = lawCoordinates b
  apply congrArg lawCoordinates
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]

def degenerations (d : ℕ) : Fibers.Relation (LawIndex d) (LawIndex d) :=
  fun x ↦ {y | Degenerates (lawOfCoordinates x) (lawOfCoordinates y)}

theorem change_closure (x : LawIndex d → ℂ) :
    zeroLocus (vanishingIdeal (Set.range (fun g ↦ change d g x))) = degenerations d x := by
  rw [change_range]
  ext y
  simp only [degenerations,Set.mem_setOf_eq,Degenerates,lawClosure,equations,
    Set.mem_preimage,lawCoordinates_lawOfCoordinates]

theorem degeneration_graph (d : ℕ) :
    ConstructibleSet (Fibers.graph (degenerations d)) := by
  simpa only [change_closure] using constructible_closure (change d)

end FiniteHilbert.Uniform
