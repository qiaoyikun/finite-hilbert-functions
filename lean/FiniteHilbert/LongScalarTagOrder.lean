import FiniteHilbert.LongScalarReadTag
import FiniteHilbert.LongScalarHasse

/-! Effective arrows and all specializations. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}

open FiniteHilbert.BinaryForms
variable {hd : 2 ≤ d} {hl : d < e} {A B : Classes (hilbert d e)} {S T : Tag}


def Tag.targets : Tag → Finset Tag
  | .zero => ∅
  | .power 0 => {.zero}
  | .power (_+1) => {.power 0}
  | .many J => J.image Tag.power

def Tag.arrow (S T : Tag) : Bool := decide (T ∈ S.targets)

def Tag.specializes (S T : Tag) (same : Bool) : Bool :=
  same || T == .zero || (S != .zero && T == .power 0) || S.arrow T

theorem Describes.zero_iff (h : Describes hd hl S A) :
    S = .zero ↔ A = origin hd hl.le := by
  cases h with
  | zero => simp
  | power hj => simp [mono_ne hd hl hj]
  | many hr _ => simp [algebra_ne hd hl hr]

theorem Describes.power_iff (h : Describes hd hl S A) (hj : j ≤ d-2) :
    S = .power j ↔ A = monoClass hd hl.le j := by
  cases h with
  | zero => simp [(mono_ne hd hl hj).symm]
  | power hs => simp [mono_inj hd hl hs hj]
  | many hr hu => simp [mono_eq hd hl hr hj,hu]

theorem Describes.arrow (h : Describes hd hl S A) (g : Describes hd hl T B) :
    S.arrow T = true ↔ B ⋖ A := by
  rw [Tag.arrow,decide_eq_true_eq]
  cases h with
  | zero =>
    simp only [Tag.targets,Finset.notMem_empty, false_iff]
    exact fun hc ↦ hc.lt.ne ((le_origin hd hl).mp hc.le)
  | @power j hj =>
    cases j with
    | zero => rw [Tag.targets,Finset.mem_singleton,g.zero_iff,covers_constant hd hl]
    | succ j =>
      rw [Tag.targets,Finset.mem_singleton,g.power_iff (Nat.zero_le _),
        covers_mono hd hl hj (Nat.succ_pos _)]
  | @many r u hr hu =>
    rw [Tag.targets,Finset.mem_image,covers hd hl hr hu]
    refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
    exact eq_comm.trans (g.power_iff ((exponent_bounds (positive hu) hj).2.trans hr))


theorem Describes.order (h : Describes hd hl S A) :
    B ≤ A ↔ ((A = B ∨ B = origin hd hl.le) ∨
      (A ≠ origin hd hl.le ∧ B = monoClass hd hl.le 0)) ∨ B ⋖ A := by
  constructor
  · intro he
    cases h with
    | zero => exact .inl (.inl (.inr ((le_origin hd hl).mp he)))
    | power hj =>
      rcases (le_mono hd hl hj).mp he with e|e|e
      · exact .inl (.inl (.inl e.symm))
      · exact .inl (.inl (.inr e))
      exact .inl (.inr ⟨mono_ne hd hl hj,e⟩)
    | @many r u hr hu =>
      rcases (le_algebra hd hl hr).mp he with e|e|e|e
      · exact .inl (.inl (.inl e.symm))
      · exact .inl (.inl (.inr e))
      · exact .inl (.inr ⟨algebra_ne hd hl hr u,e⟩)
      exact .inr ((covers hd hl hr hu).mpr e)
  rintro (((rfl|rfl)|⟨hn,rfl⟩)|hc)
  · exact le_rfl
  · exact least hd hl _
  · cases h with
    | zero => exact (hn rfl).elim
    | power hj => exact constant_le hd hl hj _
    | many hr _ => exact constant_le hd hl hr _
  exact hc.le

theorem Describes.specializes (h : Describes hd hl S A) (g : Describes hd hl T B)
    {same : Bool} (he : same = true ↔ A = B) :
    S.specializes T same = true ↔ B ≤ A := by
  simp only [Tag.specializes,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,he,
    g.zero_iff,Ne,h.zero_iff,g.power_iff (Nat.zero_le _),h.arrow g,h.order]

end FiniteHilbert.LongScalar
