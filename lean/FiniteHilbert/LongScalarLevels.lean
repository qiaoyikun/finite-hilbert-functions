import FiniteHilbert.LongScalarDimensions
import FiniteHilbert.BinaryDimensions

/-! Four levels give a grading of both geometric orders. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}
open FiniteHilbert.Presentation

variable (hd : 2 ≤ d) (hl : d < e)

theorem strata (a : Classes (hilbert d e)) :
    a = origin hd hl.le ∨ a = monoClass hd hl.le 0 ∨
      (∃ j, 0 < j ∧ j ≤ d-2 ∧ a = monoClass hd hl.le j) ∨
      ∃ r, ∃ u : Vec r, r ≤ d-2 ∧ ¬Constant u ∧ a = algebra hd hl.le u := by
  rcases normal hd hl a with h|⟨r,hr,u,rfl⟩
  · exact .inl h
  by_cases hu : Constant u
  · have hm := (mono_eq hd hl hr hr).mpr ⟨rfl,hu⟩
    rcases Nat.eq_zero_or_pos r with rfl|hp
    · exact .inr (.inl hm)
    exact .inr (.inr (.inl ⟨_,hp,hr,hm⟩))
  exact .inr (.inr (.inr ⟨_,u,hr,hu,rfl⟩))

include hd hl in
theorem unit : UnitSteps (fiberDimension (H := hilbert d e)) ∧
    UnitSteps (orbitDimension (H := hilbert d e)) := by
  refine unit_dimensions (P := Classes (hilbert d e)) (H := hilbert d e) (OrderIso.refl _) ?_
  intro a b h
  change a ⋖ b at h
  change fiberDimension a + 1 = fiberDimension b
  rcases strata hd hl b with rfl|rfl|⟨j,hj,hj',rfl⟩|⟨r,u,hr,hu,rfl⟩
  · exact (no_cover_to_origin hd hl h).elim
  · rw [(covers_constant hd hl).mp h,dim_zero hd hl,dim_constant hd hl]
  · rw [(covers_mono hd hl hj' hj).mp h,dim_constant hd hl,dim_mono hd hl hj hj']
  obtain ⟨j,hj,rfl⟩ := (covers hd hl hr hu).mp h
  obtain ⟨hp,hb⟩ := exponent_bounds (positive hu) hj
  rw [dim_mono hd hl hp (hb.trans hr),dim_many hd hl hr hu]

include hd hl in
theorem maximum_dimension (a : Classes (hilbert d e)) :
    fiberDimension a ≤ e-d+1 + min 3 (d-1) := by
  have hb := (limits hd hl a).2
  omega

theorem maximal (hr : r ≤ d-2) (hu : ¬Constant u) :
    IsMax (algebra hd hl.le u) := by
  intro a ha
  by_contra hn
  have h := fiberDimension_strictMono _ (lt_of_le_not_ge ha hn)
  rw [dim_many hd hl hr hu] at h
  exact h.not_ge ((limits hd hl a).2.trans (min_le_right _ _))

end FiniteHilbert.LongScalar
