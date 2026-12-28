import FiniteHilbert.QuaternaryPanel
import FiniteHilbert.ProfileForcing

/-! Five tests for incomparability recover every nonmaximal level. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

def levels : Fin 5 → ℕ := ![7,10,11,12,14]

theorem levels_lt (i : Fin 5) : levels i < 15 := (by decide : ∀ j, levels j < 15) i

def detects (i : Fin 21) (k : ℕ) :=
  ∃ j, fixedDim j = k ∧ ¬ Under i j ∧ ¬ Under j i

instance (i : Fin 21) (k : ℕ) : Decidable (detects i k) := by
  unfold detects
  infer_instance

set_option maxHeartbeats 2500000 in
theorem separates (i j : Fin 21) (he : fixedDim i = fixedDim j)
    (h : ∀ l, detects i (levels l) ↔ detects j (levels l)) : i = j := by
  revert i j
  decide +kernel

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

def testLabels (H : HF) (i : Fin 5) := levels i + offset H

theorem Panel.read_probe (i : Fin 21) (l : Fin 5) :
    probes (testLabels H) Set.univ (P.labels (.core i)) l ↔ detects i (levels l) := by
  constructor
  · rintro ⟨y,_,he,h₁,h₂⟩
    obtain ⟨j,rfl⟩ := P.labels.surjective y
    rw [P.orbit,testLabels,add_left_inj] at he
    rw [P.labels.le_iff_le] at h₁ h₂
    cases j with
    | core j => exact ⟨j,he,h₁,h₂⟩
    | moving t => exact ((levels_lt l).ne he.symm).elim
  rintro ⟨j,hj,h₁,h₂⟩
  refine ⟨P.labels (.core j),Set.mem_univ _,?_,?_,?_⟩
  · rw [P.orbit,testLabels,add_left_inj]
    exact hj
  · exact fun h ↦ h₁ (P.labels.le_iff_le.mp h)
  exact fun h ↦ h₂ (P.labels.le_iff_le.mp h)

theorem Panel.recover (i j : Fin 21)
    (he : orbitDimension (P.labels (.core i)) = orbitDimension (P.labels (.core j)))
    (h : probes (testLabels H) Set.univ (P.labels (.core i)) =
      probes (testLabels H) Set.univ (P.labels (.core j))) : i = j := by
  rw [P.orbit,P.orbit,add_left_inj] at he
  apply separates i j he
  intro l
  rw [← P.read_probe,← P.read_probe,h]

theorem Panel.distinguish (t : Parameter) :
    probes (testLabels H) Set.univ (P.labels (.moving t)) 3 ∧
    ¬ probes (testLabels H) Set.univ (P.labels (.core 0)) 3 := by
  rw [P.read_probe]
  refine ⟨⟨P.labels (.core 8),Set.mem_univ _,?_,?_,?_⟩,by decide⟩
  · rw [P.orbit]
    rfl
  · exact fun h ↦ P.labels.le_iff_le.mp h
  exact fun h ↦ (show ¬ Under 8 1 by decide) (P.labels.le_iff_le.mp h)

end FiniteHilbert.Segre.Four
