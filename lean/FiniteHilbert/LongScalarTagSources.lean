import FiniteHilbert.LongScalarMetrics

/-! Dimension of the set of incoming neighbours in the full complex order. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}

open FiniteHilbert.BinaryForms
variable {hd : 2 ≤ d} {hl : d < e} {A B : Classes (hilbert d e)} {S T : Tag}


def Tag.sourceDimension (d : ℕ) : Tag → Option ℕ
  | .zero => some 0
  | .power 0 => if 0 < d-2 then some 0 else none
  | .power (j+1) => if 2 ≤ d-2 then some (sourceBound d (j+1)) else none
  | .many _ => none

open FiniteHilbert.Moduli FiniteHilbert.Parameters

theorem Describes.sourceDimension (h : Describes hd hl S A) :
    affineDim (code '' {B | Arrow B A}) = (S.sourceDimension d).elim ⊥ natDim := by
  cases h with
  | zero =>
    have hs : {B | Arrow B (origin hd hl.le)} = {monoClass hd hl.le 0} :=
      Set.ext fun _ ↦ only_constant hd hl
    rw [hs,Set.image_singleton,affineDim_singleton]
    rfl
  | @power j hj =>
    cases j with
    | zero =>
      rw [Tag.sourceDimension,constant_sources hd hl]
      split
      · rename_i hn
        change _ = natDim 0
        apply le_antisymm (affineDim_le_zero_of_finite
          (((Finset.Icc 1 (d-2)).finite_toSet.image _).image _))
        rw [← affineDim_singleton (code (monoClass hd hl.le 1))]
        exact affineDim_mono (Set.singleton_subset_iff.mpr
          ⟨_,⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩,rfl⟩,rfl⟩)
      rename_i hn
      have he : Finset.Icc 1 (d-2) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      simp [he]
    | succ j =>
      rw [Tag.sourceDimension]
      split
      · exact source_dimension hd hl ‹_› (Nat.succ_pos _) hj
      rw [no_source hd hl (by omega) (Nat.succ_pos _) hj,Set.image_empty,affineDim_empty]
      rfl
  | @many r u hr hu =>
    have he : {B | Arrow B (algebra hd hl.le u)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.lt.not_ge (maximal hd hl hr hu h.le)
    rw [he,Set.image_empty,affineDim_empty]
    rfl

end FiniteHilbert.LongScalar
