import FiniteHilbert.LongScalarTagOrder
import FiniteHilbert.LongScalarLevels

/-! The finite set of target labels is complete and unambiguous. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}

open FiniteHilbert.BinaryForms
variable {hd : 2 ≤ d} {hl : d < e} {A B : Classes (hilbert d e)} {S T : Tag}


theorem has_tag (hd : 2 ≤ d) (hl : d < e) (A : Classes (hilbert d e)) :
    ∃ S, Describes hd hl S A := by
  rcases strata hd hl A with rfl|rfl|⟨j,_,hj,rfl⟩|⟨r,u,hr,hu,rfl⟩
  · exact ⟨_,.zero⟩
  · exact ⟨_,.power (Nat.zero_le _)⟩
  · exact ⟨_,.power hj⟩
  exact ⟨_,.many hr hu⟩

theorem Describes.targets_iff (h : Describes hd hl S A) :
    B ⋖ A ↔ ∃ T ∈ S.targets, Describes hd hl T B := by
  constructor
  · intro he
    obtain ⟨T,g⟩ := has_tag hd hl B
    exact ⟨T,of_decide_eq_true ((h.arrow g).mpr he),g⟩
  rintro ⟨T,ht,g⟩
  exact (h.arrow g).mp (decide_eq_true ht)

theorem Describes.target_unique (h : Describes hd hl S A) (ht : T ∈ S.targets) :
    ∃! B, Describes hd hl T B := by
  have power (j : ℕ) (hj : j ≤ d-2) : ∃! B, Describes hd hl (.power j) B :=
    ⟨_,.power hj,fun _ g ↦ (g.power_iff hj).mp rfl⟩
  cases h with
  | zero => exact (Finset.notMem_empty _ ht).elim
  | @power j hj =>
    cases j with
    | zero =>
      rw [Tag.targets,Finset.mem_singleton] at ht
      subst T
      exact ⟨_,.zero,fun _ g ↦ g.zero_iff.mp rfl⟩
    | succ =>
      rw [Tag.targets,Finset.mem_singleton] at ht
      subst T
      exact power 0 (Nat.zero_le _)
  | many hr hu =>
    rw [Tag.targets,Finset.mem_image] at ht
    obtain ⟨j,hj,rfl⟩ := ht
    exact power _ ((exponent_bounds (positive hu) hj).2.trans hr)

end FiniteHilbert.LongScalar
