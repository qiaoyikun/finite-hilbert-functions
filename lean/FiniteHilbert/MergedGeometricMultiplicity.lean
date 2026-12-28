import FiniteHilbert.TailLengths

/-! The maximal geometric multiplicity of a ranked record is the number of rows. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

theorem first_profile_bound (hr : Ranked rows) (t : ℂ) :
    profile rows.flatten t 1 ≤ rows.length := by
  induction hr with
  | nil => exact le_rfl
  | cons _ _ ht _ _ ih =>
    rw [List.flatten_cons,profile_append,ht.profile_eq,List.length_cons]
    omega

theorem first_profile_attained (hr : Ranked rows) :
    ∃ t, profile rows.flatten t 1 = rows.length := by
  induction hr with
  | nil => exact ⟨0,rfl⟩
  | @cons R rows hn hv ht hb hr ih =>
    suffices ∃ t, 0 < total R t ∧ profile rows.flatten t 1 = rows.length by
      obtain ⟨t,ht',he⟩ := this
      refine ⟨t,?_⟩
      rw [List.flatten_cons,profile_append,ht.profile_eq,he,List.length_cons]
      omega
    by_cases he : rows = []
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil R hn
      exact ⟨z.1,total_pos hv (List.mem_toFinset.mpr (List.mem_map_of_mem hz)),by simp [he]⟩
    obtain ⟨t,ht'⟩ := ih
    have hm : t ∈ rootsOf rows.flatten := by
      by_contra hf
      exact (List.length_pos_of_ne_nil he).ne (by rw [← ht',profile_off hf])
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact ⟨z.1,(hr.valid_flat _ hz).trans_le (hb _ hz),ht'⟩

theorem merge_admissible (hr : Ranked rows) (f : ℂ → ℂ) :
    Admissible (joined rows f) ↔ Admissible rows.flatten := by
  have he (R : List (Blocks ℂ)) (h : Ranked R) :
      Admissible R.flatten ↔ R.length < size R.flatten := by
    obtain ⟨t,ht⟩ := first_profile_attained h
    exact ⟨fun a ↦ ht ▸ a.2 t,fun hl ↦ ⟨h.valid_flat,
      fun s ↦ (first_profile_bound h s).trans_lt hl⟩⟩
  rw [he rows hr,joined,he _ (hr.merge f),← joined,hr.joined_size]
  simp only [mergeRows,List.length_map]

end FiniteHilbert.Segre.Kronecker
