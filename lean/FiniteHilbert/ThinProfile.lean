import FiniteHilbert.CyclicDominance

/-! Test cyclicity using only the first kernel dimensions. -/
noncomputable section
namespace FiniteHilbert.Segre.Compression

open Collision

theorem thin_iff {K : Type*} {L : Blocks K} (hv : valid L) :
    Thin L ↔ ∀ t, profile L t 1 ≤ 1 := by
  classical
  refine ⟨fun h t ↦ by rw [h.profile_eq]; exact min_le_left ..,?_⟩
  induction L with
  | nil => exact fun _ ↦ List.nodup_nil
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    obtain ⟨hm,hl⟩ := (valid_cons ..).mp hv
    intro h
    apply List.nodup_cons.mpr
    constructor
    · intro ha
      have ht := total_pos hl (show a ∈ rootsOf L from List.mem_toFinset.mpr ha)
      have hp := min_total_le L a 1
      have he := h a
      rw [profile_cons,if_pos rfl] at he
      omega
    refine ih hl fun t ↦ ?_
    have he := h t
    rw [profile_cons] at he
    omega

end FiniteHilbert.Segre.Compression
