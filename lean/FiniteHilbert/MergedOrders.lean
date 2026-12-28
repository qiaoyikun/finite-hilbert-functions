import FiniteHilbert.RankedMerge
import FiniteHilbert.CutMinorOrder
import FiniteHilbert.CollisionInequalities

/-! Common orders add across each cluster of colliding roots. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
open SymSq.Minors
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}

theorem support_drop (he : L.Perm rows.flatten) (c : ℕ) :
    rootsOf (rows.drop c).flatten ⊆ rootsOf L := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨R,hr,hz⟩ := List.mem_flatten.mp hz
  exact in_support (he.mem_iff.mpr (List.mem_flatten.mpr ⟨R,List.drop_subset _ _ hr,hz⟩))

theorem Ranked.sum_orders (hr : Ranked rows) (he : L.Perm rows.flatten)
    (h : Regular (tensor A) first) (hl : Records (op h) L)
    (f : ℂ → ℂ) (t : ℂ) (hk : k ≤ n) :
    ∑ a ∈ cluster L f t, orderAt A a k =
      total ((mergeRows rows f).drop (n-k)).flatten t := by
  rw [mergeRows,← List.map_drop]
  change _ = total (joined (rows.drop (n-k)) f) t
  rw [joined_total,total_fiber f t (support_drop he _)]
  exact Finset.sum_congr rfl fun a _ ↦ hr.order he h hl a hk

end FiniteHilbert.Segre.Collision
