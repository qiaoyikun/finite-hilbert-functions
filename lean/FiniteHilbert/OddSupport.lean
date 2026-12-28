import FiniteHilbert.OddDescent
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! The support of the odd part of a divisor has the parity of the degree. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {d : ℕ} {u : Vec d} {k L : Subfield ℂ} {hd : 2 ≤ d}
  {σ : ℂ ≃+* ℂ} {B : Finset (Vec (d+1))} {P : ℕ → Prop}

theorem odd_points (u : Vec d) : Odd (Marked.marks u Odd).card ↔ Odd d := by
  let m (a : ℂ) := (Finset.univ.filter fun i ↦ u i = a).card
  have hs : Marked.marks u Odd = (support u).filter fun a ↦ Odd (m a) := by
    ext a
    rw [Marked.mem_marks,Finset.mem_filter,mem_support]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩
  rw [hs,← Finset.odd_sum_iff_odd_card_odd]
  unfold m
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun i _ ↦ belongs u i),Finset.card_univ,Fintype.card_fin]

theorem odd_degree (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (ho : Odd d) (hc : (Marked.vectors u Odd).card = (Marked.marks u Odd).card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  odd_descent hL ((odd_points u).mpr ho) hc

theorem odd_support (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (ho : Odd (distinct u)) (hc : (Marked.vectors u (fun _ ↦ True)).card = distinct u) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  have he : Marked.marks u (fun _ ↦ True) = support u := by simp [Marked.marks,support]
  exact odd_descent (P := fun _ ↦ True) hL (by rw [he]; exact ho) (by rw [he]; exact hc)

end FiniteHilbert.Brackets
