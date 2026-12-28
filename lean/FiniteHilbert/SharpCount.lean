import FiniteHilbert.SharpClasses

/-!
# Exact count of classes attaining the sharp lower bound

This includes the field and one-generator case with truncated subtraction.
The computation never constructs a set of monomials.
-/

open HilbertModality
namespace FiniteHilbert
open Monomial Monomial.Sharp Presentation

namespace Calculator

def sharpCount (H : HF) : ℕ :=
  if H = [1] ∨ f1 H = true then
    if embDim H ≤ 1 then 1 else 0
  else if 2 ≤ embDim H ∧ wellFormed H = true then
    (sides H).card
  else 0

theorem sharpCount_bound (H : HF) : sharpCount H ≤ 2 := by
  unfold sharpCount
  split_ifs <;> first | exact sides_bound _ | decide

end Calculator

namespace Monomial.Sharp
open Side

theorem sides_card (H : HF) :
    (sides H).card = (if first ∈ sides H then 1 else 0) + (if last ∈ sides H then 1 else 0) := by
  classical
  have h : sides H =
      (if first ∈ sides H then {first} else ∅) ∪ (if last ∈ sides H then {last} else ∅) := by
    ext i
    cases i <;> split_ifs <;> simp_all
  conv_lhs => rw [h]
  split_ifs <;> decide

theorem closed (H : HF) (a : Extremal H) : ClosedOrbit a.val := by
  by_cases hn : 2 ≤ embDim H
  · have hf : ¬(H = [1] ∨ f1 H = true) := by
      intro hf
      have := (zero_iff a.val).mpr hf
      have := a.property
      omega
    exact extremal_closed a hn hf
  apply (closedOrbit_iff a.val).mpr
  intro b hb
  have := a.property
  by_contra h'
  have := fiberDimension_strictMono H (lt_iff_le_not_ge.mpr ⟨hb,h'⟩)
  omega

theorem finite (H : HF) : Finite (Extremal H) := by
  letI : Finite (Closed H) := closed_finite H
  exact Finite.of_injective (fun a : Extremal H ↦ (⟨a.val,closed H a⟩ : Closed H))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun c : Closed H ↦ c.val) h))

theorem full (H : HF) (h : H = [1] ∨ f1 H = true) :
    Nat.card (Extremal H) = if embDim H ≤ 1 then 1 else 0 := by
  have hc : Nat.card (Classes H) = 1 := by
    rcases h with h|h
    · rw [h]
      exact field_card
    exact full_card_of_test h
  obtain ⟨hs,⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp hc
  split
  · rename_i he
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b ↦ Subtype.ext (hs.elim a.val b.val)⟩,
      ⟨x,by rw [(zero_iff x).mpr h]; omega⟩⟩
  rename_i he
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun a ↦ ?_⟩
  have := (zero_iff a.val).mpr h
  have := a.property
  omega

end Monomial.Sharp

namespace Calculator

theorem sharpCount_correct (H : HF) :
    sharpCount H = Nat.card {a : Classes H // fiberDimension a = embDim H-1} := by
  unfold sharpCount
  split
  · rename_i hf
    exact (Monomial.Sharp.full H hf).symm
  rename_i hf
  split
  · rename_i h
    exact (exact_count h.1 h.2 hf).symm
  rename_i hn
  symm
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun a ↦ hn ⟨?_,(rep a.val).property.1⟩⟩
  by_contra h
  have := a.property
  exact hf ((zero_iff a.val).mp (by omega))

theorem at_most_two (H : HF) :
    Finite {a : Classes H // fiberDimension a = embDim H-1} ∧
    Nat.card {a : Classes H // fiberDimension a = embDim H-1} ≤ 2 :=
  ⟨Monomial.Sharp.finite H,(sharpCount_correct H).symm.le.trans (sharpCount_bound H)⟩

theorem two_attained :
    Nat.card {a : Classes [1,3,3] // fiberDimension a = 2} = 2 := by
  change Nat.card (Extremal [1,3,3]) = 2
  rw [← sharpCount_correct]
  decide

end Calculator
end FiniteHilbert
