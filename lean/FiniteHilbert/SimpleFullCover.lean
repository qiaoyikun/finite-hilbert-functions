import FiniteHilbert.CyclicFullOrder
import FiniteHilbert.SimpleRegularCover

/-! The greatest proper specialization of a simple pencil, including the singular boundary. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem simple_strict (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (Four.singles u) x) :
    y < x ↔ y ≤ firstPair hn := by
  by_cases h : y ∈ SingularPencil.locus n
  · have hp : Represents (pairBlocks n 1) (firstPair hn) := pair_rep _ _
    have he := singular_below hp (pair_thin _ _) h
    exact iff_of_true (he.trans (firstPair_lt hn hu hx)) he.le
  exact simple_lt hn hu hx h

theorem simple_arrow (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (Four.singles u) x) : y ⋖ x ↔ y = firstPair hn := by
  constructor
  · intro h
    exact ((simple_strict hn hu hx).mp h.lt).eq_or_lt.resolve_right
      fun h' ↦ h.2 h' (firstPair_lt hn hu hx)
  rintro rfl
  exact ⟨firstPair_lt hn hu hx,fun _ h he ↦ h.not_ge ((simple_strict hn hu hx).mp he)⟩

theorem simple_boundary (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (Four.singles u) x) : Set.Iio x = Set.Iic (firstPair hn) :=
  Set.ext fun _ ↦ simple_strict hn hu hx

end FiniteHilbert.Segre.Compression
