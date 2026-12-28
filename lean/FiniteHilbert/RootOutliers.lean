import FiniteHilbert.RootMatching
import FiniteHilbert.RootMatchTest

/-!
# The unique orbit with a block of codimension two and at least three roots
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

theorem triple_at (hu : 3 ≤ distinct u) (i : Fin d) :
    ∃ j l, Triple (u i) (u j) (u l) := by
  obtain ⟨j,hj⟩ : ∃ j, u i ≠ u j := by
    by_contra! h
    have he := (constant_iff (u := u) (by have := distinct_le u; omega : 0 < d)).mp
      (fun a b ↦ (h a).symm.trans (h b))
    omega
  by_contra! h
  have he := two_of_pair hj (fun l ↦ by
    by_cases hl : u i = u l
    · exact .inl hl.symm
    exact .inr (not_ne_iff.mp (fun e ↦ h j l ⟨hj,hl,e⟩)).symm)
  omega

theorem outside_pair {i j l} (h : Triple (u i) (u j) (u l)) :
    ({j,l} : Finset (Fin d)) ⊆ (block u i)ᶜ ∧ ({j,l} : Finset (Fin d)).card = 2 := by
  have hjl : j ≠ l := fun e ↦ h.2.2 (congrArg _ e)
  simp [Finset.insert_subset_iff,h.1.symm,h.2.1.symm,hjl]

theorem outside_bound (hu : 3 ≤ distinct u) (i : Fin d) :
    2 ≤ d - mult u i := by
  obtain ⟨j,l,h⟩ := triple_at hu i
  obtain ⟨hs,hc⟩ := outside_pair h
  simpa only [hc,Finset.card_compl,Fintype.card_fin,mult] using Finset.card_le_card hs

theorem outliers {i j l} (h : Triple (u i) (u j) (u l)) (hm : d - mult u i = 2) :
    ∀ a, u a = u i ∨ a = j ∨ a = l := by
  obtain ⟨hs,hc⟩ := outside_pair h
  have he : ({j,l} : Finset (Fin d)) = (block u i)ᶜ :=
    Finset.eq_of_subset_of_card_le hs (by rw [hc,Finset.card_compl,Fintype.card_fin]; exact hm.le)
  intro a
  by_cases ha : u a = u i
  · exact .inl ha
  have hb : a ∈ (block u i)ᶜ := by simp [ha]
  rw [← he] at hb
  exact .inr (by simpa using hb)

theorem outlier_blocks {i : Fin d} (hu : 3 ≤ distinct u) (hm : d - mult u i = 2) (a b) :
    u a = u b ↔ a = b ∨ (u a = u i ∧ u b = u i) := by
  obtain ⟨j,l,ht⟩ := triple_at hu i
  rcases outliers ht hm a with ha|rfl|rfl <;>
    rcases outliers ht hm b with hb|rfl|rfl <;> simp_all [Triple] <;> aesop

theorem match_outliers (hu : 3 ≤ distinct u) (hv : 3 ≤ distinct v)
    {i p} (hi : d - mult u i = 2) (hp : d - mult v p = 2) :
    ∃ σ : Equiv.Perm (Fin d), v ∘ σ ∈ images u := by
  obtain ⟨σ,hσ⟩ := matched_blocks (u := u) (v := v) (i := i) (j := p) (by omega)
  obtain ⟨j,l,ht⟩ := triple_at hu i
  refine ⟨σ,match_three ?_ ht ?_⟩
  · intro a b
    rw [outlier_blocks hu hi,Function.comp_apply,Function.comp_apply,outlier_blocks hv hp,
      σ.injective.eq_iff,hσ,hσ]
  intro a
  rcases outliers ht hi a with ha|ha|ha
  · exact .inl ha
  · exact .inr (.inl (congrArg u ha))
  exact .inr (.inr (congrArg u ha))

end FiniteHilbert.BinaryForms
