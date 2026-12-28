import FiniteHilbert.Full
import FiniteHilbert.StretchedOrder
import FiniteHilbert.OneQuadric
import FiniteHilbert.ShortBinary

/-!
# The singleton and rank chains

The boundary n = 2 in the one-quadric classification is the first
binary diagram. Both constructions give the same labelled classes.
-/

namespace FiniteHilbert

theorem short_eq_oneQuadric :
    Binary.Short.diagram (a := 2) le_rfl = OneQuadric.diagram (n := 2) le_rfl :=
  Subsingleton.elim _ _

end FiniteHilbert
