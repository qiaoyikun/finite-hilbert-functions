import FiniteHilbert.BinaryDimensions
import FiniteHilbert.Classification
import FiniteHilbert.OrbitTable

/-!
# Matching F4 dimension formulas to the classified labels

The classification transports the three string diagrams along
equalities between two writings of their Hilbert functions.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Row
open Presentation

private theorem transported {P : Type} [PartialOrder P] {H K : HF}
    (h : H = K) (e : P ≃o Classes H) (v : P) :
    fiberDimension ((Eq.mp (congrArg (fun L ↦ P ≃o Classes L) h) e) v) =
      fiberDimension (e v) := by
  subst K
  rfl

variable {s t : ℕ}

theorem short_dimension (ht : 1 ≤ t) (v : Fin (t+1)) :
    fiberDimension ((f4zero t ht).iso v) = (f4zero t ht).dimension v := by
  have he : Binary.Short.H (t+1) = [1,2] ++ block 2 t := by
    simp [Binary.Short.H,TwoStrings.hilbert,block,List.replicate_succ]
  exact (transported he (Binary.Short.diagram (a := t+1) (by omega)) v).trans
    (Nat.eq_sub_of_add_eq (Binary.Short.dimensions ht v))

theorem middle_dimension (ht : 1 ≤ t) (v : Binary.Middle.Vertex t) :
    fiberDimension ((f4one t ht).iso v) = (f4one t ht).dimension v := by
  have he : Binary.Middle.H (t+1) = [1,2] ++ block 2 t ++ [1] := by
    simp [Binary.Middle.H,TwoStrings.hilbert,block,List.replicate_succ]
  exact (transported he (Binary.Middle.diagram ht) v).trans
    (Nat.eq_sub_of_add_eq (Binary.Middle.dimensions ht v))

theorem long_dimension (ht : 1 ≤ t) (hs : 2*t ≤ s) (v : (Binary.triangle t).V) :
    fiberDimension ((f4long t s ht hs).iso v) = (f4long t s ht hs).dimension v := by
  have he : TwoStrings.hilbert (t+1) s = [1,2] ++ block 2 t ++ block 1 s := by
    simp [TwoStrings.hilbert,block,List.replicate_succ]
  have hl := Binary.Long.dimensions ht hs v
  rw [add_assoc] at hl
  exact (transported he (Binary.Long.diagram ht hs) v).trans (Nat.eq_sub_of_add_eq hl)

end FiniteHilbert.Row
