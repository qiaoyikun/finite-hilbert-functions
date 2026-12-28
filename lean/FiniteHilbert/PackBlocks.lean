import FiniteHilbert.ProfileSupport
import FiniteHilbert.SegreUnique

/-! Packing all blocks at one label into a single block. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}

def Thin (R : Blocks K) : Prop := (R.map Prod.fst).Nodup

theorem total_off (h : t ∉ rootsOf L) : total L t = 0 :=
  (profile_total (le_refl (size L)) t).symm.trans (profile_off h _)

theorem total_pos (hv : valid L) (h : t ∈ rootsOf L) : 0 < total L t := by
  induction L with
  | nil => simp [rootsOf] at h
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    obtain ⟨hm,hl⟩ := (valid_cons ..).mp hv
    rw [total_cons]
    by_cases he : a = t
    · rw [if_pos he]
      omega
    exact Nat.lt_of_lt_of_le (ih hl (by simpa [rootsOf,he,Ne.symm he] using h))
      (Nat.le_add_left ..)

theorem Thin.profile_eq (h : Thin R) (t : K) (j : ℕ) :
    profile R t j = min j (total R t) := by
  induction R with
  | nil => simp
  | cons z R ih =>
    obtain ⟨a,m⟩ := z
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp h
    by_cases e : a = t
    · subst t
      have ho : a ∉ rootsOf R := by simpa [rootsOf] using ha
      simp [total_off ho,profile_off ho]
    simp [e,ih hr]

def rowOf (L : Blocks K) (b : K → ℕ) : Blocks K :=
  (rootsOf L).toList.map fun a ↦ (a,b a)

theorem thin_row (L : Blocks K) (b : K → ℕ) : Thin (rowOf L b) := by
  simp [Thin,rowOf,Function.comp_def,Finset.nodup_toList]

theorem total_row (L : Blocks K) (b : K → ℕ) (t : K) :
    total (rowOf L b) t = if t ∈ rootsOf L then b t else 0 := by
  simp [total,rowOf,Function.comp_def,Finset.sum_map_toList,Finset.sum_ite_eq']

def pack (L : Blocks K) := rowOf L (total L)

theorem pack_valid (hv : valid L) : valid (pack L) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact total_pos hv (Finset.mem_toList.mp ha)

theorem pack_size (hv : valid L) : size (pack L) = size L := by
  simpa [size,pack,rowOf,Function.comp_def,Finset.sum_map_toList] using
    (sum_total_iff hv (rootsOf L)).mpr (Finset.Subset.refl _)

theorem pack_total (L : Blocks K) (t : K) : total (pack L) t = total L t := by
  rw [pack,total_row]
  split
  · rfl
  · exact (total_off (by assumption)).symm

theorem Thin.pack_perm (h : Thin L) (hv : valid L) : (pack L).Perm L := by
  refine (profile_iff (pack_valid hv) hv).mpr fun t j ↦ ?_
  have ht : Thin (pack L) := thin_row ..
  rw [ht.profile_eq,h.profile_eq,pack_total]

end FiniteHilbert.Segre.Collision
