import FiniteHilbert.LongScalarMetrics
import Mathlib.Data.Finset.Sort

/-! Ordered outgoing labels, with maximality also valid at the smallest degrees. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}

open FiniteHilbert.BinaryForms
variable {hd : 2 ≤ d} {hl : d < e} {A B : Classes (hilbert d e)} {S T : Tag}


def Tag.neighbours : Tag → List Tag
  | .zero => []
  | .power 0 => [.zero]
  | .power (_+1) => [.power 0]
  | .many J => (J.sort (· ≤ ·)).map Tag.power

theorem Tag.neighbours_spec (S : Tag) :
    S.neighbours.Nodup ∧ ∀ T, T ∈ S.neighbours ↔ T ∈ S.targets := by
  cases S with
  | zero => simp [neighbours,targets]
  | power j => cases j <;> simp [neighbours,targets]
  | many J =>
    refine ⟨(Finset.sort_nodup _ _).map (show Function.Injective Tag.power from
      fun _ _ h ↦ Tag.power.inj h),?_⟩
    simp [neighbours,targets]

def Tag.maximal (d : ℕ) (S : Tag) := decide (S.level = min 3 (d-1))

open FiniteHilbert.Presentation

theorem Describes.maximal_iff (h : Describes hd hl S A) : S.maximal d = true ↔ IsMax A := by
  rw [Tag.maximal,decide_eq_true_eq]
  constructor
  · intro he B hab
    by_contra hn
    have hh := fiberDimension_strictMono _ (lt_of_le_not_ge hab hn)
    rw [h.dimension,Tag.dimension,he] at hh
    exact hh.not_ge (maximum_dimension hd hl B)
  intro hm
  have hn : ∀ B, ¬Arrow B A := fun _ g ↦ g.lt.not_ge (hm g.le)
  clear hm
  cases h with
  | zero => exact (hn _ ((covers_constant hd hl).mpr rfl)).elim
  | @power j hj =>
    cases j with
    | zero =>
      by_cases hs : 1 ≤ d-2
      · exact (hn _ ((covers_mono hd hl hs (by decide)).mpr rfl)).elim
      rw [Tag.level]
      omega
    | succ j =>
      by_cases hs : 2 ≤ d-2
      · obtain ⟨B,hB⟩ := source_exists hd hl hs (Nat.succ_pos _) hj
        exact (hn B hB).elim
      rw [Tag.level]
      omega
  | many hr hu =>
    have := many_length hu
    rw [Tag.level]
    omega

end FiniteHilbert.LongScalar
