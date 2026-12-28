import FiniteHilbert.TransitiveWeights
import FiniteHilbert.BinaryTableReport

/-! A form over the prime field supplies a common rational input for both integral tables. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Moments Descent Polynomial
variable {t m n : ℕ}

local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

theorem rational_tables_of_coefficients (hd : 2 ≤ d) (hu : coefficientField ℚ₀ u = ℚ₀) :
    ∃ b : ℕ → ℚ, Rat.castHom ℂ ∘ b = splitParameters u ∧
      (tableReport d b).relation.Represents ((relationDiagram hd).map u) ∧
      (tableReport d b).output.Represents ((outputDiagram hd).map u) ∧
      HasForm ℤ ((relationDiagram hd).map u) ∧ HasForm ℤ ((outputDiagram hd).map u) := by
  have he (i) : ∃ q : ℚ, (q : ℂ) = splitParameters u i := by
    have hm := splitParameters_mem ℚ₀ u i
    rw [hu] at hm
    exact hm
  choose b hb using he
  have hb' : (fun i ↦ (b i : ℂ)) = splitParameters u := funext hb
  obtain ⟨hr,ho⟩ := split_vertices hd (RingHom.id ℂ) u
  have hr' : atRelation hd (splitParameters u) = (relationDiagram hd).map u := hr
  have ho' : atOutput hd (splitParameters u) = (outputDiagram hd).map u := ho
  obtain ⟨ha,hc⟩ := tableReport_correct hd b
  have hf := both_integral hd b
  rw [hb',hr'] at ha
  rw [hb',ho'] at hc
  rw [hb',hr',ho'] at hf
  exact ⟨b,hb',ha,hc,hf⟩

end FiniteHilbert.BinaryForms
