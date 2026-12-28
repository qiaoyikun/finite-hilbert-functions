import FiniteHilbert.ChainQuery
import FiniteHilbert.FlagFormulas

/-!
# Multiplicities of maximal chain lengths

Each entry gives the number of arrows and the number of maximal chains
with that many arrows. The formula requires no enumeration of classes.
-/

open HilbertModality
namespace FiniteHilbert

def Row.chainProfile {H : HF} : Row H → List (ℕ × ℕ)
  | .field | .f1 .. => [(0,1)]
  | .f2 n _ _ _ | .f3 n _ => [(n-1,1)]
  | .f4zero t _ => [(t,1)]
  | .f4one t _ => [(t+2,t+1)]
  | .f4long t _ _ _ => [(2*t+1,Flags.fastCatalan (t+1))]
  | .f5 .. | .f8a => [(2,1)]
  | .f6 .. => [(3,2)]
  | .f7short => [(5,13)]
  | .f7long .. => [(5,15)]
  | .f8b => [(4,2)]
  | .f8c => [(6,3)]
  | .f9zero | .f11a => [(4,1),(5,2)]
  | .f9tail .. => [(5,10),(6,20)]
  | .f10 m _ => [(m+6,Flags.quartic (m+3))]
  | .f11b => [(6,1)]
  | .f12 .. => [(6,8)]

theorem Row.chain_support {H : HF} (r : Row H) :
    r.chainProfile.map Prod.fst = r.heights := by cases r <;> rfl

def Calculator.chainProfile? (H : HF) : Option (List (ℕ × ℕ)) :=
  (Calculator.row? H).map Row.chainProfile

end FiniteHilbert
