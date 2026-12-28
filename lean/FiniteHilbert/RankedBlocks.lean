import FiniteHilbert.LongestBlocks

/-! Ordering the blocks at every root at once. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}

inductive Ranked : List (Blocks K) → Prop
  | nil : Ranked []
  | cons {R : Blocks K} {rows : List (Blocks K)} (hne : R ≠ []) (hv : valid R) (ht : Thin R)
      (hb : ∀ z ∈ rows.flatten, z.2 ≤ total R z.1)
      (hr : Ranked rows) : Ranked (R :: rows)

theorem Ranked.valid_flat (hr : Ranked rows) : valid rows.flatten := by
  induction hr with
  | nil => exact valid_nil
  | cons _ hv _ _ _ ih =>
    intro z hz
    exact (List.mem_append.mp hz).elim (hv z) (ih z)

theorem ranked_exists {L : Blocks K} (hv : valid L) :
    ∃ rows, Ranked rows ∧ L.Perm rows.flatten := by
  by_cases hn : L = []
  · exact ⟨[],.nil,by simp [hn]⟩
  obtain ⟨M,h⟩ := head_perm hv
  have v : valid (headRow L ++ M) := fun z hz ↦ hv z (h.mem_iff.mpr hz)
  have hne := head_ne hn
  have hlen : M.length < L.length := by
    rw [h.length_eq,List.length_append]
    exact Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil hne)
  obtain ⟨rows,hr,he⟩ := ranked_exists (L := M)
    (fun z hz ↦ v z (List.mem_append_right _ hz))
  refine ⟨headRow L :: rows,.cons hne (fun z hz ↦ v z (List.mem_append_left _ hz))
    (thin_row ..) ?_ hr,h.trans (he.append_left _)⟩
  intro z hz
  have hz' := h.mem_iff.mpr (List.mem_append_right _ (he.mem_iff.mpr hz))
  have ha : z.1 ∈ rootsOf L := List.mem_toFinset.mpr (List.mem_map_of_mem hz')
  rw [headRow,total_row,if_pos ha]
  exact le_maxAt hz'
termination_by L.length

end FiniteHilbert.Segre.Collision
