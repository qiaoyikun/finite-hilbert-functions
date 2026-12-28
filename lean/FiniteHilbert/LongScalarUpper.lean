import FiniteHilbert.LongScalarFields

/-! Two distinct roots remove exactly the translation and dilation freedoms. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

theorem rank_anchored (k : Subfield ℂ) {S : Set ℂ} (hs : S.Finite)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) : trSize k S ≤ S.ncard - 2 := by
  have h : ({0,1} : Set ℂ) ⊆ S := Set.insert_subset h0 (Set.singleton_subset_iff.mpr h1)
  have hn := Set.ncard_diff_add_ncard_of_subset h hs
  rw [Set.ncard_pair zero_ne_one] at hn
  have hf : (S \ {0,1}).Finite := hs.diff
  refine (trSize_le_of_subset k hf ?_).trans ((trSize_le k hf).trans (by omega))
  intro z hz
  by_cases ht : z ∈ ({0,1} : Set ℂ)
  · rcases ht with rfl|ht
    · exact zero_mem _
    rw [Set.mem_singleton_iff.mp ht]
    exact one_mem _
  exact subset_fieldOf _ _ ⟨hz,ht⟩

theorem chart_card (u : Vec r) (j l : Fin r) :
    (Set.range (chart u j l)).ncard ≤ (Set.range u).ncard := by
  have hr : Set.range (chart u j l) =
      (fun z ↦ (z-u j)/(u l-u j)) '' Set.range u := by rw [← Set.range_comp]; rfl
  rw [hr]
  exact Set.ncard_image_le (Set.finite_range _)

variable (hd : 2 ≤ d) (hl : d < e) (k : Subfield ℂ)

theorem origin_count : count k (origin hd hl.le) = 0 :=
  (count_zero k _).mpr (form_iff_fixed.mpr fun σ _ ↦ twist_origin hd hl.le σ)

theorem count_le_distinct (hr : r ≤ d-2) (u : Vec r) :
    count k (algebra hd hl.le u) ≤ (Set.range u).ncard - 2 := by
  by_cases hc : ∀ i j, u i = u j
  · rw [algebra_constant hd hl hr hc]
    suffices h : count k (algebra hd hl.le (0 : Vec r)) = 0 by omega
    apply (count_zero _ _).mpr
    apply form_iff_fixed.mpr
    intro σ _
    rw [twist_algebra,show σ ∘ (0 : Vec r) = 0 by exact funext fun _ ↦ map_zero _]
  push_neg at hc
  obtain ⟨i,j,hij⟩ := hc
  have h0 : 0 ∈ Set.range (chart u j i) := ⟨j,by simp [chart]⟩
  have h1 : 1 ∈ Set.range (chart u j i) := ⟨i,div_self (sub_ne_zero.mpr hij)⟩
  rw [algebra_chart hd hl hr hij,(normalized_parameters hd hl hr k _ h0 h1).2]
  exact (rank_anchored k (Set.finite_range _) h0 h1).trans
    (Nat.sub_le_sub_right (chart_card u j i) _)

end FiniteHilbert.LongScalar
