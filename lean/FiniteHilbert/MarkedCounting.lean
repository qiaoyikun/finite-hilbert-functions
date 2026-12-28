import FiniteHilbert.MarkedDescent

/-! Bound the descent degree by counting only distinct factors of one multiplicity. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open scoped Classical
variable {P : ℕ → Prop}

def marks (u : Vec d) (P : ℕ → Prop) : Finset ℂ :=
  (Finset.univ.filter fun i ↦ P (mult u i)).image u

theorem mem_marks : a ∈ marks u P ↔ ∃ i, P (mult u i) ∧ u i = a := by
  simp [marks]

theorem card_le_marks (u : Vec d) (P : ℕ → Prop) :
    (vectors u P).card ≤ (marks u P).card := by
  rw [show vectors u P = (marks u P).image (fun a ↦ normalize d (polynomial u a)) by
    rw [vectors,marks,Finset.image_image]; rfl]
  exact Finset.card_image_le

theorem marks_le (u : Vec d) (P : ℕ → Prop) : (marks u P).card ≤ distinct u := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_marks.mp ha
  exact belongs u i

theorem card_le (u : Vec d) (P : ℕ → Prop) : (vectors u P).card ≤ d :=
  (card_le_marks u P).trans ((marks_le u P).trans (distinct_le u))

theorem weight_le (u : Vec d) (P : ℕ → Prop) {m : ℕ} (h : ∀ n, P n → m ≤ n) :
    (marks u P).card * m ≤ d := by
  have hh := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (marks u P) u
  calc
    _ = ∑ _a ∈ marks u P, m := by simp
    _ ≤ ∑ a ∈ marks u P, (Finset.univ.filter fun i ↦ u i = a).card := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_marks.mp ha
      exact h _ hi
    _ ≤ d := by
      rw [hh]
      exact (Finset.card_filter_le _ _).trans (by simp)

theorem count_bound (u : Vec d) {m : ℕ} (hm : 0 < m) :
    (vectors u (fun n ↦ n = m)).card ≤ d/m :=
  (Nat.le_div_iff_mul_le hm).mpr ((Nat.mul_le_mul_right _ (card_le_marks _ _)).trans
    (weight_le _ _ fun _ h ↦ h.ge))

end FiniteHilbert.BinaryForms.Marked
