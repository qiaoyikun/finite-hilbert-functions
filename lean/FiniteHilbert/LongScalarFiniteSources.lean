import FiniteHilbert.LongScalarOutlier
import FiniteHilbert.LongScalarValencies

/-! The three small cases with finitely many sources at positive powers. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem two_sources {j : ℕ} (hn : d-2 = 2) (hp : 0 < j) (hj : j ≤ d-2) :
    {a | Arrow a (monoClass hd hl.le j)} = {algebra hd hl.le (pair 2 1)} := by
  have hr := hn.ge
  ext a
  constructor
  · intro h
    obtain ⟨r,u,hs,hu,_,rfl⟩ := (source_iff hd hl hp hj).mp h
    have := many_length hu
    obtain rfl : r = 2 := by omega
    exact two_unique hd hl hr hu
  rintro rfl
  apply (mono_cover hd hl hr (pair_many le_rfl) hj).mpr
  rcases (by omega : j = 1 ∨ j = 2) with rfl|rfl
  · exact first_simple le_rfl
  exact mem_exponents.mpr (.inl rfl)

theorem three_sources (hn : d-2 = 3) :
    {a | Arrow a (monoClass hd hl.le 2)} =
      {algebra hd hl.le (pair 2 1),algebra hd hl.le (pair 3 1)} := by
  have h2 : 2 ≤ d-2 := by omega
  ext a
  constructor
  · intro h
    obtain ⟨r,u,hs,hu,he,rfl⟩ := (source_iff hd hl (by decide) h2).mp h
    have := many_length hu
    rcases (by omega : r = 2 ∨ r = 3) with rfl|rfl
    · exact .inl (two_unique hd hl h2 hu)
    rcases mem_exponents.mp he with hbad|⟨i,hi⟩
    · omega
    exact .inr (outlier hd hl hs (i := i) (by omega))
  rintro (rfl|h)
  · exact (mono_cover hd hl h2 (pair_many le_rfl) h2).mpr (mem_exponents.mpr (.inl rfl))
  rw [Set.mem_singleton_iff.mp h]
  exact (mono_cover hd hl hn.ge (pair_many (by decide)) h2).mpr (pair_second (by decide : 2 ≤ 3))

theorem three_number (hn : d-2 = 3) :
    {a | Arrow a (monoClass hd hl.le 2)}.encard = 2 := by
  rw [three_sources hd hl hn]
  exact Set.encard_pair (fun h ↦ (by decide : (2:ℕ) ≠ 3)
    (same_length hd hl (by omega) hn.ge h))

end FiniteHilbert.LongScalar
