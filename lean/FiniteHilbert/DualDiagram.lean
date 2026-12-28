import FiniteHilbert.DualFields
import FiniteHilbert.DualTopology
import FiniteHilbert.InducedDiagram
import FiniteHilbert.UniformValency

/-!
# Order and the distinguished arithmetic subdiagrams under annihilators
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.SymSq

variable {n q r : ℕ} (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
  (hs : q+r = monomialCount n 2)

theorem dual_valencies (a : Classes [1,n,q]) :
    valencies (dualEquiv hn hq hr hs a) = valencies a :=
  valencies_congr (dualOrderIso hn hq hr hs) a

variable (k : Subfield ℂ)

def dualLevelOrder (i : ℕ) :
    {a : Classes [1,n,q] // count k a = i} ≃o {b : Classes [1,n,r] // count k b = i} where
  toEquiv := dualLevel hn hq hr hs k i
  map_rel_iff' := (dualOrderIso hn hq hr hs).le_iff_le

def dualAlgebraic :
    Diagrams.algebraic k [1,n,q] ≃o Diagrams.algebraic k [1,n,r] :=
  dualLevelOrder hn hq hr hs k 0

theorem dual_algebraic_arrow (a b : Diagrams.algebraic k [1,n,q]) :
    Arrow (dualAlgebraic hn hq hr hs k a) (dualAlgebraic hn hq hr hs k b) ↔
      Arrow a.val b.val :=
  (apply_covBy_apply_iff (dualAlgebraic hn hq hr hs k)).trans (Diagrams.arrow_iff a b)

def twoEight (k : Subfield ℂ) :
    Diagrams.algebraic k [1,4,2] ≃o Diagrams.algebraic k [1,4,8] :=
  dualAlgebraic (by decide) (by decide) (by decide) (by decide) k

end FiniteHilbert.SymSq
