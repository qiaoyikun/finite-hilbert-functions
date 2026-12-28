import FiniteHilbert.PackBlocks
import FiniteHilbert.ProfileDominance

/-! A cyclic record dominates precisely the records with the same multiplicities. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {K : Type*} {L M : Blocks K}

theorem min_total_le (L : Blocks K) (t : K) (j : ℕ) :
    min j (total L t) ≤ profile L t j := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    rw [profile_cons,total_cons]
    split <;> omega

theorem Thin.dominates (ht : Thin L) (hv : valid L) (hs : size L = size M) :
    Dominates L M ↔ total L = total M := by
  refine ⟨fun hd ↦ funext (hd.totals hv hs),?_⟩
  intro he a j
  rw [ht.profile_eq,he]
  exact min_total_le M _ _

theorem pack_dominates (L : Blocks K) : Dominates (pack L) L := by
  intro t j
  have h : Thin (pack L) := thin_row ..
  rw [h.profile_eq,pack_total]
  exact min_total_le _ _ _

end FiniteHilbert.Segre.Collision
