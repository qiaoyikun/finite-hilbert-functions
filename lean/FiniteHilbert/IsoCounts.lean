import FiniteHilbert.LabelledSymmetry
import FiniteHilbert.SymmetryCounts

/-!
# Joint counts with and without dimension labels
-/

open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

def both? (H K : HF) : Option (ℕ × ℕ) :=
  (isomorphisms? H K).map fun n ↦ (n,if H = K then n else 0)

theorem both_defined (H K : HF) :
    (both? H K).isSome ↔
      (Nonempty (Classes H) ∧ Finite (Classes H)) ∧
      (Nonempty (Classes K) ∧ Finite (Classes K)) := by
  rw [both?,Option.isSome_map,isomorphisms_defined]

theorem both_correct (r : Row H) (s : Row K) :
    both? H K = some (Nat.card (Classes H ≃o Classes K),Nat.card (Labelled H K)) := by
  rw [both?,isomorphisms_correct r s,Option.map_some,labelled_size r]
  split
  · subst K; rw [size r]
  rfl

end FiniteHilbert.Symmetry
