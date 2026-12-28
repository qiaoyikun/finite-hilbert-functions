import FiniteHilbert.CountPartitionLists
import FiniteHilbert.SimpleRegularCount
import FiniteHilbert.SegreParameter

/-! Recover the small regular counts and the arrow from the simple quartic family. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
open Four
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem small_counts : partCount 2 = 2 ∧ partCount 3 = 3 ∧ partCount 4 = 5 := by
  simp only [partCount_eq]
  decide

theorem three_count {u : Vec 3} {x : Classes [1,3,2]} (hu : Function.Injective u)
    (hx : Represents (singles u) x) : (regularBelow x).ncard = 5 := by
  rw [simple_count (by decide) hu hx,small_counts.2.1,show 3-1 = 2 by rfl,small_counts.1]

theorem generic_count (t : Four.Parameter) : (regularBelow (generic t)).ncard = 8 := by
  unfold generic
  rw [simple_count (by decide) (roots_of_parameter t).choose_spec.1 (simple_represents _),small_counts.2.2,
    show 4-1 = 3 by rfl,small_counts.2.1]

theorem pair31 : firstPair (by decide : 3 ≤ 4) = discrete 1 := by
  apply ((pair_rep _ _).eq_iff (table_represents 1)).mpr
  refine ⟨1,0,1,-1,by simp,by simp [Avoids],?_⟩
  change (moved [(0,1),(1,3)] 1 0 1 (-1 : ℂ)).Perm [(0,3),(1,1)]
  simpa [moved,Segre.move] using List.Perm.swap ((0:ℂ),3) ((1:ℂ),1) []

theorem generic_cover (t : Four.Parameter) {x : Classes [1,4,2]}
    (hx : x ∉ SingularPencil.locus 4) : x ⋖ generic t ↔ x = discrete 1 := by
  unfold generic
  rw [simple_cover (by decide) (roots_of_parameter t).choose_spec.1 (simple_represents _) hx,pair31]

end FiniteHilbert.Segre.Collision
