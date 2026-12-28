import FiniteHilbert.SegreScore

/-! When the multiplicities at a finite set of roots exhaust the block list. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical
variable {K : Type*} {L M : Blocks K} {t : K} {n j : ℕ}

def rootsOf (L : Blocks K) : Finset K := (L.map Prod.fst).toFinset

theorem profile_total (h : size L ≤ j) (t : K) : profile L t j = total L t := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    rw [size_cons] at h
    rw [profile_cons,total_cons,min_eq_right (by omega),ih (by omega)]

theorem profile_off (h : t ∉ rootsOf L) (j : ℕ) : profile L t j = 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    have ha : a ≠ t ∧ t ∉ rootsOf L := by simpa [rootsOf,eq_comm] using h
    simp [ha.1,ih ha.2]

theorem sum_total_le (L : Blocks K) (S : Finset K) :
    ∑ t ∈ S, total L t ≤ size L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    simp only [total_cons,Finset.sum_add_distrib,Finset.sum_ite_eq,size_cons]
    split <;> omega

theorem sum_total_iff (h : valid L) (S : Finset K) :
    ∑ t ∈ S, total L t = size L ↔ rootsOf L ⊆ S := by
  induction L with
  | nil => simp [rootsOf]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp h
    have hs : rootsOf ((a,m)::L) = insert a (rootsOf L) := by simp [rootsOf]
    rw [hs,Finset.insert_subset_iff]
    simp only [total_cons,Finset.sum_add_distrib,Finset.sum_ite_eq,size_cons]
    by_cases ha : a ∈ S
    · simp [ha,ih hL]
    have := sum_total_le L S
    simp [ha]
    omega

theorem roots_card (h : valid L) : (rootsOf L).card ≤ size L := by
  induction L with
  | nil => simp [rootsOf]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp h
    have hs : rootsOf ((a,m)::L) = insert a (rootsOf L) := by simp [rootsOf]
    rw [hs,size_cons]
    exact (Finset.card_insert_le _ _).trans (by have := ih hL; omega)

end FiniteHilbert.Segre
