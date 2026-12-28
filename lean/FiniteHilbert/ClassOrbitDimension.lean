import FiniteHilbert.ArbitraryStratum
import FiniteHilbert.GenericFibre

/-!
# Geometric meaning of the number of parameters of an individual algebra

Taking all conjugates adds the same number to the law and presentation
dimensions. Their dimensions are those of the actual unions of orbits,
equivalently those of the corresponding closures.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} (k : Subfield ℂ) (a : Classes H)

theorem code_classOrbit_dim :
    affineDim (code '' classOrbit k a) = natDim (count k a) := by
  rw [code_classOrbit,conjugates_dimension,code_rank]

theorem classOrbit_law :
    lawDim (laws (classOrbit k a)) = natDim (tableMax k a) := by
  have hs : classOrbit k a ⊆ stratum H (orbitDimension a) := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact hσ.dimension a
  rw [laws_dimension hs,code_classOrbit_dim,tableMax,Nat.add_comm,natDim_add]

theorem classOrbit_presentation :
    familyDimension (classOrbit k a) = natDim (count k a + fiberDimension a) := by
  have he := classOrbit_law k a
  rw [family_shift,tableMax,orbit_shift,← Nat.add_assoc,natDim_add (_ + _)] at he
  exact add_natDim_injective _ he

end FiniteHilbert.Parameters
