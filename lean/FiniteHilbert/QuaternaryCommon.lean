import FiniteHilbert.PencilFixedOrder
import FiniteHilbert.MarkedDiagramIso

/-! The exceptional and common lower sets are principal ideals. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

open CofiniteDiagram

def chart : ℂ ≃ Parameter :=
  Equiv.optionSubtype (some TerminalQuartic.special)
    ⟨Equiv.swap none (some TerminalQuartic.special),Equiv.swap_apply_left _ _⟩

theorem common_eq : common (Classes [1,4,2]) = Set.Iic (discrete 1) := by
  ext x
  change (Set.Ioi x).Infinite ↔ x ≤ discrete 1
  constructor
  · intro h
    by_contra hn
    apply h
    apply (Set.finite_range fixed).subset
    intro y hy
    rcases core_full y with ⟨i,rfl⟩|⟨t,rfl⟩
    · exact ⟨i,rfl⟩
    exact (hn (under_one.mp hy)).elim
  intro h
  letI : Infinite Parameter := chart.infinite_iff.mp inferInstance
  refine (Set.infinite_range_of_injective generic_injective).mono ?_
  rintro _ ⟨t,rfl⟩
  exact under_one.mpr h

theorem typical_iff (x : Classes [1,4,2]) :
    x ∈ typical (Classes [1,4,2]) ↔ ∃ s, x = generic s := by
  constructor
  · intro hx
    rcases maximal.mp hx.1 with rfl|h
    · have h₂ : fixed 2 < discrete 0 := ((fixed_arrow 0 2).mpr (by decide)).lt
      have ht := (common_iff hx).mp h₂
      rw [common_eq] at ht
      exact ((show ¬Under 2 1 by decide) ((fixed_iff 2 1).mp ht)).elim
    exact h
  rintro ⟨s,rfl⟩
  refine ⟨generic_max _,?_⟩
  rw [common_eq]
  exact Set.ext fun _ ↦ under_one

theorem exceptional_eq : exceptional (Classes [1,4,2]) = Set.Iic (discrete 0) := by
  ext x
  rw [exceptional,Set.mem_compl_iff,typical_iff,Set.mem_Iic,← fixed_range]
  constructor
  · exact fun h ↦ (core_full _).resolve_right h
  rintro ⟨i,rfl⟩ ⟨s,hs⟩
  exact generic_ne_core s i hs.symm

def underOneEquiv : {i // Under i 1} ≃ Set.Iic (discrete 1) :=
  Equiv.ofBijective (fun i ↦ ⟨fixed i.val,(fixed_iff _ 1).mpr i.property⟩) (by
    constructor
    · exact fun _ _ h ↦ Subtype.ext (fixed_inj (congrArg Subtype.val h))
    rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := fixed_range.mpr ((Set.mem_Iic.mp hx).trans merge01)
    exact ⟨⟨i,(fixed_iff _ 1).mp hx⟩,rfl⟩)

theorem lower_counts : Nat.card (common (Classes [1,4,2])) = 16 ∧
    Nat.card (exceptional (Classes [1,4,2])) = 21 := by
  rw [common_eq,exceptional_eq,← Nat.card_congr underOneEquiv]
  refine ⟨?_,fixed_counts.1⟩
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end FiniteHilbert.Segre.Four
