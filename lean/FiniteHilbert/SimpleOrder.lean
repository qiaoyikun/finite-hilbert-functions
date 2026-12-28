import FiniteHilbert.PencilCoreArrows
import FiniteHilbert.PencilOrderTest

/-! Every simple class is maximal, with a single lower cover independent of the parameter. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open SingularPencil

variable {i : Fin 21} {x : Classes [1,4,2]} {t s : Parameter}

theorem fixed_le_generic : fixed i ≤ generic s ↔ Under i 1 := by
  refine ⟨fun h ↦ ?_,fun h ↦ cone_le h s⟩
  rcases cases_core i with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [fixed_reg] at h
    have hc : ∀ j, kind j = 0 ∨ kind j = 1 → Under (reg j) 1 := by decide
    exact hc k (generic_test h)
  exact (show ∀ j, Under (sing j) 1 by decide) k

theorem not_generic_le_fixed (t : Parameter) (i : Fin 21) : ¬generic t ≤ fixed i := by
  intro h
  rcases cases_core i with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [fixed_reg] at h
    exact no_generic h
  rw [fixed_sing] at h
  exact generic_regular t (SingularPencil.lower 4 h (point_in_locus k))

theorem generic_max (s : Parameter) : IsMax (generic s) := by
  intro x h
  rcases core_full x with ⟨i,rfl⟩|⟨t,rfl⟩
  · exact (not_generic_le_fixed s i h).elim
  exact (congrArg generic (generic_le h)).ge

theorem under_one : x < generic t ↔ x ≤ discrete 1 := by
  constructor
  · intro h
    rcases core_full x with ⟨i,rfl⟩|⟨s,rfl⟩
    · change fixed i ≤ fixed 1
      exact core_le (fixed_le_generic.mp h.le)
    exact (h.ne (congrArg generic (generic_le h.le))).elim
  intro h
  exact lt_of_le_of_lt h (lt_of_le_of_ne (generic_to_one t) (generic_ne t 1).symm)

theorem generic_arrow : Arrow (generic t) x ↔ x = discrete 1 := by
  constructor
  · intro h
    exact ((under_one.mp h.lt).eq_or_lt).resolve_right fun k ↦ h.2 k (under_one.mpr le_rfl)
  rintro rfl
  exact ⟨under_one.mpr le_rfl,fun _ hx hy ↦ hx.not_ge (under_one.mp hy)⟩

theorem fixed_range : (∃ i, x = fixed i) ↔ x ≤ discrete 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    change fixed i ≤ fixed 0
    exact core_le ((show ∀ j, Under j 0 by decide) i)
  intro h
  change x ≤ fixed 0 at h
  exact (core_full x).resolve_right fun ⟨t,ht⟩ ↦ not_generic_le_fixed t 0 (ht ▸ h)

theorem maximal : IsMax x ↔ x = discrete 0 ∨ ∃ t, x = generic t := by
  constructor
  · intro hm
    rcases core_full x with h|h
    · exact .inl (hm.eq_of_le (fixed_range.mp h))
    exact .inr h
  rintro (rfl|⟨t,rfl⟩)
  · intro y h
    rcases core_full y with k|⟨t,rfl⟩
    · exact fixed_range.mp k
    change fixed 0 ≤ generic t at h
    exact ((show ¬Under 0 1 by decide) (fixed_le_generic.mp h)).elim
  exact generic_max _

end FiniteHilbert.Segre.Four
