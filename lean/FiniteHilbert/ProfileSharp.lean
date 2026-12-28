import FiniteHilbert.ClosedProfile
import FiniteHilbert.SharpCount

/-! The first possible nonzero dimension and the orbit data in a profile. -/

open HilbertModality
namespace FiniteHilbert.Calculator
open Monomial Presentation

variable {H : HF} {p k : ℕ}

theorem profile_sharp (H : HF) :
    (profileMap H).getD (embDim H-1) 0 = sharpCount H := by
  rw [profile_value,sharpCount_correct]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
    (p := fun a : Classes H ↦ ClosedOrbit a)
    (q := fun a : Classes H ↦ fiberDimension a = embDim H-1)
    (fun {a} h ↦ Sharp.closed H ⟨a,h⟩))

theorem closedProfile_sharp (H : HF) (k : ℕ) :
    (embDim H-1,k) ∈ closedProfile H ↔ 0 < k ∧ k = sharpCount H := by
  rw [closedProfile,Multiplicity.mem_entries,profile_sharp]

theorem profile_dimensions (h : (p,k) ∈ closedProfile H) :
    0 < k ∧ k = Nat.card {a : Closed H // dimensionsOf a.val = dimensionData H p} := by
  obtain ⟨hk,he⟩ := ((closedProfile_correct H).2 p k).mp h
  refine ⟨hk,he.trans (Nat.card_congr (Equiv.subtypeEquivRight (fun a ↦ ?_)))⟩
  exact ⟨fun hp ↦ (dimensionData_spec a.val hp).symm,
    fun hd ↦ congrArg Dimensions.presentation hd⟩

end FiniteHilbert.Calculator
