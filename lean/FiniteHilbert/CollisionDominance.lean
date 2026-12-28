import FiniteHilbert.MergedOrders
import FiniteHilbert.ProfileDominance

/-! The minor inequalities are equivalent to dominance after a rowwise merge. -/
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

theorem Ranked.bounds_iff (hr : Ranked rows) (he : L.Perm rows.flatten)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) (f : ℂ → ℂ) :
    Bounds A B L f ↔ Deformation.Dominates (joined rows f) M := by
  have hmrg := hr.merge f
  constructor
  · intro hb t j
    refine ((profile_pair g hm t).minimum j _).mpr fun k hk ↦ ?_
    have hle := hb t k hk
    rw [hr.sum_orders he h hl f t hk] at hle
    exact (hmrg.cut_le (n-k) t j).trans (Nat.add_le_add_left hle _)
  intro hd t k hk
  rw [hr.sum_orders he h hl f t hk]
  let j := maxAt ((mergeRows rows f).drop (n-k)).flatten t
  have hu := (hd t j).trans ((profile_pair g hm t).upper hk j)
  rw [joined,hmrg.cut_eq (n-k) t] at hu
  exact Nat.le_of_add_le_add_left hu

end FiniteHilbert.Segre.Collision
