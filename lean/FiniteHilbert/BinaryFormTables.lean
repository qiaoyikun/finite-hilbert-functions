import FiniteHilbert.BinaryFormInputs
import FiniteHilbert.BinaryTableReport

/-!
# Effective integral multiplication tables from any nonzero rational form

The returned natural number is the shear. The report includes the integer
scaling factor, all d rescaled entries and the two multiplication tables.
-/

open HilbertModality
namespace FiniteHilbert.BinaryForms

variable {d s : ℕ} {b : ℕ → ℚ} {p : Tables}

def formTables? (d : ℕ) (b : ℕ → ℚ) : Option (ℕ × Tables) :=
  (pivot? d b).map fun s ↦ (s,tableReport d (normalizedAt d b (s : ℚ)))

theorem formTables_none (hd : 2 ≤ d) :
    formTables? d b = none ↔ ∀ i, i ≤ d → b i = 0 := by
  simp only [formTables?,Option.map_eq_none_iff,zero_input hd (Rat.castHom ℂ)]

theorem formTables_correct (hd : 2 ≤ d) (h : formTables? d b = some (s,p)) :
    pivot? d b = some s ∧ s ≤ d ∧ p = tableReport d (normalizedAt d b (s : ℚ)) ∧
      ∃ hb : full (suffix d) (Rat.castHom ℂ ∘ b) ≠ 0,
        p.relation.Represents (atForm hd _ hb) ∧
        p.output.Represents ((duality hd).dual (atForm hd _ hb)) := by
  obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩
  refine ⟨hr,(pivot_some hr).1,rfl,nonzero_of_pivot hd _ hr,?_⟩
  obtain ⟨h₁,h₂⟩ := pivot_vertices hd (Rat.castHom ℂ) hr
  rw [h₂,h₁]
  exact tableReport_correct hd _

theorem rationalForm_integral (hd : 2 ≤ d) (hb : full (suffix d) (Rat.castHom ℂ ∘ b) ≠ 0) :
    Descent.HasForm ℤ (atForm hd _ hb) ∧
    Descent.HasForm ℤ ((duality hd).dual (atForm hd _ hb)) := by
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp
    (mt (pivot_failure hd (Rat.castHom ℂ)).mp hb)
  obtain ⟨h₁,h₂⟩ := pivot_vertices hd (Rat.castHom ℂ) hs
  rw [h₂,h₁]
  exact both_integral hd _

end FiniteHilbert.BinaryForms
