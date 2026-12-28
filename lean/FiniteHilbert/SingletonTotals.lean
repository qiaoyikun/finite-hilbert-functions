import FiniteHilbert.CyclicDominance
import FiniteHilbert.DiagonalRecord
import FiniteHilbert.RankedCut
import FiniteHilbert.TrackedRoots

/-! Total multiplicities one force the full record, with no Jordan choices left. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
open Four

theorem thin_singles (hu : Function.Injective u) : Thin (singles u) := by
  rw [Thin,singles,List.map_ofFn,List.nodup_ofFn]
  exact hu

theorem total_singles (u : Vec n) (t : ℂ) :
    total (singles u) t = Fintype.card {i // u i = t} := by
  rw [← profile_total (show size (singles u) ≤ n+1 from
    (Diagonal.size_singles u).le.trans (Nat.le_succ _)),
    Diagonal.profile_singles _ _ (Nat.succ_pos _)]

theorem reduced_total (hu : Function.Injective u) (t : ℂ) : total (singles u) t ≤ 1 := by
  rw [total_singles,Fintype.card_le_one_iff]
  exact fun i j ↦ Subtype.ext (hu (i.property.trans j.property.symm))

theorem relabel_singles (u : Vec n) (f : ℂ → ℂ) :
    relabel (singles u) f = singles (f ∘ u) := by
  rw [relabel,singles,List.map_ofFn]
  rfl

theorem reduced_perm (hu : Function.Injective u) (hv : valid M)
    (he : total (singles u) = total M) : (singles u).Perm M := by
  rw [profile_iff (Diagonal.record u).pos hv]
  intro t j
  cases j with
  | zero => simp
  | succ j =>
    have h := reduced_total hu t
    rw [he] at h
    rw [(thin_singles hu).profile_eq,he]
    exact le_antisymm (min_total_le _ _ _) ((profile_le _ _ _).trans (by omega))

end FiniteHilbert.Segre.Collision
