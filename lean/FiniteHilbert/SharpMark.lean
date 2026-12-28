import FiniteHilbert.IndependentSimple
import FiniteHilbert.TranscendenceLimit

/-! The four-point threshold for guaranteed marked descent is sharp in every larger degree. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {hd : 2 ≤ d} {t : ℕ} {L : Subfield ℂ}

theorem sharp_mark (hd : 2 ≤ d) (hs : 5 ≤ d) (hk : Available k d) :
    ∃ (u : Vec d) (t : ℕ), let K := coefficientField k u
      let M := moduliField k ((relationDiagram hd).map u)
      AlgebraicIndependent k u ∧ distinct u = d ∧ First u t ∧
      HasForm K ((relationDiagram hd).map u) ∧ HasForm K ((outputDiagram hd).map u) ∧
      M ≤ K ∧ ∀ L : Subfield ℂ, ∀ hL : M ≤ L, L ≤ K →
        Irreducible (markedOver hL t (fun _ ↦ True)) ∧
        IsLeast (markDegrees L u (fun _ ↦ True)) d ∧
        ∀ i, ¬ Set.range (Marked.vector u i) ⊆ (L : Set ℂ) := by
  obtain ⟨u,hu⟩ := (available_tuple k d).mp hk
  obtain ⟨t,ht,_⟩ := first_table hd u
  obtain ⟨ha,hb⟩ := coefficientField_forms hd k u
  exact ⟨u,t,hu,simple_support hu.injective,ht,ha,hb,moduli_le_coefficients hd k u,
    fun _ hL hK ↦ ⟨simple_irreducible hu hs hL hK ht.1,simple_cost hu hs hL hK,
      simple_obstruction hu hs hL hK⟩⟩

theorem sharp_mark_countable (hd : 2 ≤ d) (hs : 5 ≤ d) (k : Subfield ℂ) [Countable k] :
    ∃ u : Vec d, let K := coefficientField k u
      let M := moduliField k ((relationDiagram hd).map u)
      IsLeast (markDegrees M u (fun _ ↦ True)) d ∧
      IsLeast (markDegrees K u (fun _ ↦ True)) d ∧
      HasForm K ((relationDiagram hd).map u) ∧ HasForm K ((outputDiagram hd).map u) ∧
      ∀ i, ¬ Set.range (Marked.vector u i) ⊆ (K : Set ℂ) := by
  obtain ⟨u,_,_,_,_,ha,hb,hk,h⟩ := sharp_mark hd hs (available_countable k d)
  exact ⟨u,(h _ le_rfl hk).2.1,(h _ hk le_rfl).2.1,ha,hb,(h _ hk le_rfl).2.2⟩

end FiniteHilbert.BinaryForms
