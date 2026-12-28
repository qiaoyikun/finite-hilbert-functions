import FiniteHilbert.PackBlocks
import Mathlib.Data.List.Count

/-! Peeling off one longest block at each distinct root. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}

def maxAt (L : Blocks K) (t : K) : ℕ :=
  L.toFinset.sup (fun z ↦ if z.1 = t then z.2 else 0)

theorem le_maxAt {z : K × ℕ} (h : z ∈ L) : z.2 ≤ maxAt L z.1 := by
  have he := Finset.le_sup (f := fun u : K × ℕ ↦ if u.1 = z.1 then u.2 else 0)
    (List.mem_toFinset.mpr h)
  simpa [maxAt] using he

theorem maxAt_le (h : ∀ z ∈ L, z.1 = t → z.2 ≤ m) : maxAt L t ≤ m := by
  apply Finset.sup_le
  intro z hz
  split
  · exact h _ (List.mem_toFinset.mp hz) (by assumption)
  · exact Nat.zero_le _

theorem maxAt_mem (hv : valid L) (ht : t ∈ rootsOf L) : (t,maxAt L t) ∈ L := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  have hp := lt_of_lt_of_le (hv z hz) (le_maxAt hz)
  obtain ⟨⟨a,m⟩,ha,he⟩ := Finset.exists_mem_eq_sup L.toFinset
    ⟨z,List.mem_toFinset.mpr hz⟩ (fun u ↦ if u.1 = z.1 then u.2 else 0)
  change maxAt L z.1 = if a = z.1 then m else 0 at he
  split at he
  · subst a
    rw [he]
    exact List.mem_toFinset.mp ha
  · omega

def headRow (L : Blocks K) := rowOf L (maxAt L)

theorem head_perm (hv : valid L) : ∃ M, L.Perm (headRow L ++ M) := by
  have hnd : (headRow L).Nodup := List.Nodup.of_map Prod.fst (thin_row ..)
  have hsub : headRow L ⊆ L := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact maxAt_mem hv (Finset.mem_toList.mp ha)
  exact ⟨_,(List.subperm_append_diff_self_of_count_le
    (List.subperm_ext_iff.mp (hnd.subperm hsub))).symm⟩

theorem head_ne (h : L ≠ []) : headRow L ≠ [] := by
  cases L with
  | nil => contradiction
  | cons z L => simp [headRow,rowOf,rootsOf]

end FiniteHilbert.Segre.Collision
