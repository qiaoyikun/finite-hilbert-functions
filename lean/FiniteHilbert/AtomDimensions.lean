import FiniteHilbert.BinaryOrderIsos
import FiniteHilbert.DimensionData

/-!
# Dimension labels under arbitrary terminal order isomorphisms

The position among the three levels determines the presentation
dimension. The other two dimensions follow from the Hilbert function.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

open Calculator

theorem source_dimension {x : S} (hx : x ∈ exactSet h J) :
    fiberDimension x.val = 3 := by
  obtain ⟨u,hu,hs,_⟩ := (exact_iff h x).mp hx
  rw [← hu,D.dim,min_eq_left hs]

include h g in
theorem preserve_fibre (hd : 0 < d) (x : S) :
    fiberDimension (q x).val = fiberDimension x.val := by
  rcases disjunction h hd x with rfl | ⟨i,hi,rfl⟩ | ⟨J,hx⟩
  · rw [bottom_eq h g hd hd q]
    change fiberDimension (E.map (pure d)) = fiberDimension (D.map (pure d))
    rw [E.dim,D.dim]
  · rw [map_atom h g q hi]
    change fiberDimension (E.map (pair d (index h g q i))) = fiberDimension (D.map (pair d i))
    rw [D.dim,E.dim,pair_count hi,pair_count (index_valid h g q hi)]
  exact (source_dimension g ((exact_map h g q x).mpr hx)).trans (source_dimension h hx).symm

theorem presentation (D : Diagram H d) (E : Diagram G d) (hd : 0 < d)
    (f : Classes H ≃o Classes G) (x : Classes H) :
    fiberDimension (f x) = fiberDimension x :=
  preserve_fibre (all_vertices D) (all_vertices E) ((onFull H G).symm f) hd ⟨x,trivial⟩

theorem intrinsic (D : Diagram H d) (hd : 0 < d) (f : Classes H ≃o Classes H)
    (x : Classes H) : dimensionsOf (f x) = dimensionsOf x := by
  rw [← dimensionData_spec _ (presentation D D hd f x),dimensionData_spec _ rfl]

end FiniteHilbert.BinaryForms.Common
