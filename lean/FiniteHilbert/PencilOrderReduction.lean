import FiniteHilbert.FourExclusions

/-! All other non-comparisons follow by transitivity and antisymmetry. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

theorem Separated.necessary (h : Separated) {i j : Fin 21} (he : fixed i ≤ fixed j) :
    Under i j := by
  have hn := h.exclude he
  rcases cases_core i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cases_core j with ⟨j,rfl⟩|⟨j,rfl⟩
  · have hd := he
    rw [fixed_reg,fixed_reg] at hd
    rcases regular_cases_test i j (discrete_test hd) with yes|rev|no
    · exact yes
    · exact .inl (fixed_inj (le_antisymm he (core_le rev)))
    exact (hn no).elim
  · rw [fixed_reg,fixed_sing] at he
    exact (discrete_regular i (SingularPencil.lower 4 he (point_in_locus j))).elim
  · exact (cross_cases_test _ _).resolve_right hn
  exact (sing_comparison i j).mp he

theorem separated_iff : Separated ↔ ∀ i j, fixed i ≤ fixed j ↔ Under i j := by
  constructor
  · exact fun h _ _ ↦ ⟨h.necessary,core_le⟩
  intro hc
  constructor <;> rw [hc] <;> decide

end FiniteHilbert.Segre.Four
