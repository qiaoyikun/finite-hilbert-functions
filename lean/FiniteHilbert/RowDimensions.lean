import FiniteHilbert.BinaryDimensionTransport
import FiniteHilbert.DimensionBound
import FiniteHilbert.SevenDimensions
import FiniteHilbert.EightDimensions
import FiniteHilbert.NineDimensions
import FiniteHilbert.TenDimensions
import FiniteHilbert.PencilDimensions
import FiniteHilbert.DefectDimensions
import FiniteHilbert.TernaryDimensions

/-! The dimension formula at every vertex of every finite Hasse diagram. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Row
open Presentation

variable {H : HF}

theorem dimension_eq (r : Row H) (v : r.diagram.V) :
    fiberDimension (r.iso v) = r.dimension v := by
  cases r with
  | field => exact (zero_iff _).mpr (.inl rfl)
  | f1 n e hn he => exact (zero_iff _).mpr (.inr (full_test hn he))
  | f2 n s hn hs =>
    change _ = (n-1)*s + pairCount n - pairCount (n-(v : Fin n).val)
    simp only [pairCount_eq]
    exact Nat.eq_sub_of_add_eq (Stretch.dimension (by omega : 1 ≤ n) hs v)
  | f3 n hn =>
    have h := OneQuadric.dimension (by omega : 2 ≤ n) v
    change _ = pairCount (n+1) - 1 - pairCount (n-(v : Fin n).val)
    rw [pairCount_eq,pairCount_eq,Nat.sub_sub]
    rw [add_assoc] at h
    exact Nat.eq_sub_of_add_eq h
  | f4zero t ht => exact short_dimension ht v
  | f4one t ht => exact middle_dimension ht v
  | f4long t s ht hs => exact long_dimension ht hs v
  | f5 s hs =>
    match s with
    | 0 => omega
    | t+1 => exact ScalarTail.Three.dimensions t v
  | f6 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact ScalarTail.Four.dimensions t v
  | f7short => exact Seven.short_dimensions v
  | f7long s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Seven.long_dimensions t (by omega) v
  | f8a => exact Eight.dim_three v
  | f8b => exact Eight.dim_four v
  | f8c => exact Eight.dim_five v
  | f9zero => exact Pencils.output_dimensions (v : Fixed.pencils.Vertex).idx
  | f9tail s hs =>
    match s with
    | 0 => omega
    | t+1 => exact Nine.dimensions t v
  | f10 m hm => exact Ten.dimensions m hm v
  | f11a => exact Pencils.relation_dimensions (v : Fixed.pencils.Vertex).idx
  | f11b => exact Eleven.dimension_list Eleven.basis.some v
  | f12 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Twelve.dimension_list t (v : Fixed.f12.Vertex).idx

theorem dimensions (r : Row H) (v : r.diagram.V) :
    Calculator.dimensionData H (r.dimension v) = Calculator.dimensionsOf (r.iso v) :=
  Calculator.dimensionData_spec _ (r.dimension_eq v)

theorem drop (r : Row H) (v w : r.diagram.V) :
    orbitDimension (r.iso v) - orbitDimension (r.iso w) = r.dimension v - r.dimension w ∧
    derivations (r.iso w) - derivations (r.iso v) = r.dimension v - r.dimension w := by
  rw [← derivation_drop,drop_eq,dimension_eq,dimension_eq]
  exact ⟨rfl,rfl⟩

end FiniteHilbert.Row
