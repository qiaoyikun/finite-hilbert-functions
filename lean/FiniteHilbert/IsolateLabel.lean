import FiniteHilbert.CoverTails

/-! Isolate any chosen root and collect all others at a second point. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem admissible_of_two (hl : valid L) (hc : 1 < (rootsOf L).card) : Admissible L := by
  refine ⟨hl,fun t ↦ ?_⟩
  obtain ⟨b,hb,hn⟩ := Finset.exists_mem_ne hc t
  have hp := total_pos hl hb
  have hs := sum_total_le L {b,t}
  rw [Finset.sum_pair hn] at hs
  exact (profile_le _ _ _).trans_lt (by omega)

theorem isolate_image (ha : a ∈ rootsOf L) (hc : 1 < (rootsOf L).card) :
    (rootsOf L).image (BinaryForms.exception a 0 1) = {0,1} := by
  obtain ⟨b,hb,hn⟩ := Finset.exists_mem_ne hc a
  apply Finset.Subset.antisymm
  · intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    unfold BinaryForms.exception
    split <;> simp
  rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨Finset.mem_image.mpr ⟨a,ha,if_pos rfl⟩,Finset.mem_image.mpr ⟨b,hb,if_neg hn⟩⟩

theorem Ranked.isolate (hr : Ranked rows) (hx : Represents rows.flatten x)
    (ha : a ∈ rootsOf rows.flatten) (hc : 1 < (rootsOf rows.flatten).card) :
    ∃ z, Represents (joined rows (BinaryForms.exception a 0 1)) z ∧ z ≤ x ∧
      (rootsOf (joined rows (BinaryForms.exception a 0 1))).card = 2 := by
  let f := BinaryForms.exception a 0 1
  have he : (rootsOf (joined rows f)).card = 2 := by
    rw [hr.merge_support,isolate_image ha hc,Finset.card_pair zero_ne_one]
  have hm := admissible_of_two (hr.joined_valid f) (by omega)
  obtain ⟨z,hz⟩ := (admissible_iff ((hr.joined_size f).trans hx.properties.2)).mp hm
  exact ⟨z,hz,(hr.regular_iff (List.Perm.refl _) hx hz).mpr
    ⟨f,.inr ⟨a,0,1,rfl⟩,fun _ _ ↦ le_rfl⟩,he⟩

end FiniteHilbert.Segre.Collision
