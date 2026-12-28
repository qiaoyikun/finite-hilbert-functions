import FiniteHilbert.ExtremeLabels
import FiniteHilbert.DropProfile

/-! Summarize finite diagrams without allocating all classes or arrows. -/

open HilbertModality
namespace FiniteHilbert.Calculator

structure Summary where
  row : String
  classes : ℕ
  covers : ℕ
  components : ℕ
  largeDrops : ℕ
  lengths : List ℕ
  ranked : Bool
  largest : String × Dimensions
  closed : String × Dimensions
  deriving Repr, DecidableEq

def summary {H : HF} (r : Row H) : Summary :=
  let names := extremeKeys r
  ⟨rowName r,r.numbers.1,r.numbers.2,r.peaks,r.largeCount,r.heights,
    decide (H ≠ [1,3,2] ∧ H ≠ [1,3,4]),
    (render (style r) names.1,dimensionData H r.locusDimension),
    (render (style r) names.2,dimensionData H (r.dimension r.smallest))⟩

def summary? (H : HF) : Option Summary := (row? H).map summary

end FiniteHilbert.Calculator
