import FiniteHilbert.DualTopology
import FiniteHilbert.StretchedOrder

/-!
# A single quadratic relation (F3)

Dualize the stretched chain with just one quadratic output. The label i
has relation rank i + 1, as proved in OneQuadricDimensions.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.OneQuadric
open SymSq

variable {n q : ℕ}

def diagramAux (hn : 0 < n) (hq : 0 < q) (hd : monomialCount n 2 = q+1) :
    Fin n ≃o Classes [1,n,q] :=
  (Stretch.diagram hn (s := 1) le_rfl).trans (dualOrderIso hn (by decide) hq (by omega))

abbrev hilbert (n : ℕ) := [1,n,Nat.choose (n+1) 2 - 1]

theorem size_ge_two (hn : 2 ≤ n) : 2 ≤ monomialCount n 2 := by
  have ht : monomialCount n 2 = n + n.choose 2 := by
    change (n+1).choose 2 = _
    rw [Nat.choose_succ_succ _ 1,Nat.choose_one_right]
  exact ht.symm ▸ hn.trans (Nat.le_add_right _ _)

/-- The chain has n elements indexed by the rank minus one.
The case n = 2 is the first short diagram in F4. -/
def diagram (hn : 2 ≤ n) : Fin n ≃o Classes (hilbert n) := by
  have ht := size_ge_two hn
  apply diagramAux (show 0 < n by omega) (q := monomialCount n 2 - 1)
  · omega
  · omega

theorem dual_pair (hn : 2 ≤ n) (i : Fin n) :
    DualPair (n := n) (q := 1) (r := monomialCount n 2 - 1)
      (Stretch.diagram (by omega : 1 ≤ n) (s := 1) le_rfl i) (diagram hn i) := by
  have ht := size_ge_two hn
  exact dual_spec (n := n) (q := 1) (r := monomialCount n 2 - 1) (by omega) (by omega)
    (by omega) _

theorem counts (hn : 2 ≤ n) :
    Nat.card (Classes (hilbert n)) = n ∧ coverCount (Classes (hilbert n)) = n-1 :=
  chain_counts (diagram hn)

theorem covers (hn : 2 ≤ n) (p r : Fin n) :
    diagram hn p ⋖ diagram hn r ↔ p.val + 1 = r.val :=
  (apply_covBy_apply_iff _).trans (chain_cov p r)

end FiniteHilbert.OneQuadric
