import FiniteHilbert.LongScalarLevels
import FiniteHilbert.Neighbours

/-! Incoming arrows at the positive powers. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem source_iff {j : ℕ} (hp : 0 < j) (hj : j ≤ d-2) {a : Classes (hilbert d e)} :
    Arrow a (monoClass hd hl.le j) ↔
      ∃ r, ∃ u : Vec r, r ≤ d-2 ∧ ¬Constant u ∧ j ∈ exponents u ∧ a = algebra hd hl.le u := by
  constructor
  · intro h
    have hh := (unit hd hl).1 h
    rw [dim_mono hd hl hp hj] at hh
    rcases strata hd hl a with rfl|rfl|⟨i,hi,hi',rfl⟩|⟨r,u,hr,hu,rfl⟩
    · exact (no_cover_to_origin hd hl h).elim
    · rw [dim_constant hd hl] at hh
      omega
    · rw [dim_mono hd hl hi hi'] at hh
      omega
    exact ⟨r,u,hr,hu,(mono_cover hd hl hr hu hj).mp h,rfl⟩
  rintro ⟨r,u,hr,hu,he,rfl⟩
  exact (mono_cover hd hl hr hu hj).mpr he

theorem many_length (hu : ¬Constant u) : 2 ≤ r := by
  by_contra! hh
  apply hu
  intro i j
  exact congrArg u (Fin.ext (by omega))

theorem source_exists {j : ℕ} (hn : 2 ≤ d-2) (hp : 0 < j) (hj : j ≤ d-2) :
    ∃ a, Arrow a (monoClass hd hl.le j) := by
  rcases eq_or_lt_of_le (show 1 ≤ j from hp) with rfl|h
  · exact ⟨_,(mono_cover hd hl hn (pair_many le_rfl) hj).mpr (first_simple le_rfl)⟩
  exact ⟨_,(mono_cover hd hl hj (pair_many h) hj).mpr (mem_exponents.mpr (.inl rfl))⟩

theorem no_source {j : ℕ} (hn : d-2 < 2) (hp : 0 < j) (hj : j ≤ d-2) :
    {a | Arrow a (monoClass hd hl.le j)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨_,_,hr,hu,_⟩ := (source_iff hd hl hp hj).mp ha
  exact hn.not_ge ((many_length hu).trans hr)

end FiniteHilbert.LongScalar
