import FiniteHilbert.VaryingRows
import FiniteHilbert.IsolatedRows

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


/-- All contributions other than F2 and the long part of F4.
Only the count of Pascal pairs and the one-missing-quadric test
need number-theoretic input. -/
def remainingRows (l extra : ℕ) : ℕ × ℕ :=
  point 1 l • (1,0) + (extra + trivialCount l) • (1,0) +
  squareCount l • (column l,column l-1) + short l +
  ray 7 1 l • (3,2) + ray 12 1 l • (5,5) +
  (point 10 l + ray 12 1 l) • weight7 l +
  (point 9 l + (point 12 l + point 15 l)) • weight8 l +
  ray 6 1 l • weight9 l + num10 l • (3*l-8,6*l-23) +
  (point 8 l + point 16 l) • weight11 l + ray 12 1 l • (10,13)

def remainder (l : ℕ) := remainingRows l (ordered l)

/-- Exact weighted counts over the actual isomorphism classes for
every length, including the small lengths. -/
theorem exact_totals (l : ℕ) :
    totals l = chainSum l + triangleSum ((l-3)/4) + remainder l := by
  have h₄ := (((field.join full).join chains).join single_relation).join binary
  have h₈ := (((h₄.join cubic).join quartic).join seven).join eight
  have h := (((h₈.join nine).join ten).join eleven).join twelve
  rw [h.totals l,remainder,remainingRows]
  simp only [add_assoc,add_left_comm,add_comm]


end FiniteHilbert.Length
