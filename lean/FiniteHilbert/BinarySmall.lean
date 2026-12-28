import FiniteHilbert.BinaryShort

/-!
# The degree two and degree three diagrams from the root argument
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

theorem small_output {d : ℕ} (hd : 2 ≤ d) (hs : d ≤ 3) :
    Nonempty (Fin d ≃o Classes (outputs d)) :=
  ⟨(outputDiagram hd).shortChain hd hs⟩

theorem small_chains {d : ℕ} (hd : 2 ≤ d) (hs : d ≤ 3) :
    Nonempty (Fin d ≃o Classes (profile 2 d d)) ∧
      Nonempty (Fin d ≃o Classes (profile 2 d 1)) := by
  rw [← relations_eq hd]
  exact ⟨⟨(relationDiagram hd).shortChain hd hs⟩,small_output hd hs⟩

theorem small_counts {d : ℕ} (hd : 2 ≤ d) (hs : d ≤ 3) :
    Nat.card (Classes (profile 2 d d)) = d ∧ Nat.card (Classes (profile 2 d 1)) = d := by
  obtain ⟨⟨e⟩,⟨f⟩⟩ := small_chains hd hs
  rw [← Nat.card_congr e.toEquiv,← Nat.card_congr f.toEquiv,Nat.card_fin]
  trivial

end FiniteHilbert.BinaryForms
