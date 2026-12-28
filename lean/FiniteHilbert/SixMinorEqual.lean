import FiniteHilbert.SixMinorRank
import FiniteHilbert.MinorAlignment

/-! Even the same coordinates work in every degree for the singular pencils. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Six.MinorExample

theorem equal (k : ℕ) : system (pair false) k = system (pair true) k := by
  by_cases h₀ : k = 0
  · subst k; exact empty_size _ _
  by_cases h₄ : k = 4
  · subst k; rw [four,four]
  by_cases h₅ : 4 < k
  · rw [upper _ _ h₅,upper _ _ h₅]
  rw [lower _ _ (by omega) (by omega),lower _ _ (by omega) (by omega)]

theorem shared : Simultaneous (pair false) (pair true) := by
  refine ⟨LinearEquiv.refl ℂ _,fun k ↦ ?_⟩
  change (system (pair false) k).map LinearMap.id = _
  rw [Submodule.map_id,equal]

end FiniteHilbert.Segre.Six.MinorExample
