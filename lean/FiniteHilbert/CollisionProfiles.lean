import FiniteHilbert.RegularRecordOrder

/-! Monotonicity at each individual root, even when several roots coalesce. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem total_push {K K' : Type*} (L : Blocks K) (f : K → K') (t : K) :
    total L t ≤ total (relabel L f) (f t) := by
  rw [total_fiber f _ (Finset.subset_insert t (rootsOf L))]
  exact Finset.single_le_sum (f := total L) (fun _ _ ↦ Nat.zero_le _) (by simp)

theorem profile_push {K K' : Type*} {rows : List (Blocks K)}
    (hr : Ranked rows) (f : K → K') (t : K) (j : ℕ) :
    profile rows.flatten t j ≤ profile (joined rows f) (f t) j := by
  induction hr with
  | nil => exact le_rfl
  | @cons R rows _ _ ht _ _ ih =>
    have hp : Thin (pack (relabel R f)) := thin_row ..
    rw [List.flatten_cons,joined_cons,profile_append,profile_append,ht.profile_eq,
      hp.profile_eq,pack_total]
    exact Nat.add_le_add (min_le_min_left _ (total_push R f t)) ih

theorem profiles (hx : Represents L x) (hy : Represents M y) (h : y ≤ x) :
    ∃ f, Allowed L f ∧ ∀ t j, profile L t j ≤ profile M (f t) j := by
  obtain ⟨rows,hr,he⟩ := ranked_exists hx.properties.1.1
  obtain ⟨f,hf,hd⟩ := (hr.regular_iff he hx hy).mp h
  refine ⟨f,hf,fun t j ↦ ?_⟩
  have ep : profile L t j = profile rows.flatten t j := (he.map _).sum_eq
  rw [ep]
  exact (profile_push hr f t j).trans (hd (f t) j)

end FiniteHilbert.Segre.Determinants
