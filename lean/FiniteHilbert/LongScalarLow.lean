import FiniteHilbert.LongScalarOrder

/-! Covers in the three lowest levels, including n = 0. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem mono_ne (hr : r ≤ d-2) : monoClass hd hl.le r ≠ origin hd hl.le :=
  algebra_ne hd hl hr _

theorem no_cover_to_origin {a : Classes (hilbert d e)} :
    ¬ a ⋖ origin hd hl.le := fun h ↦ h.lt.ne ((le_origin hd hl).mp h.le)

theorem below_constant {a : Classes (hilbert d e)} :
    a < monoClass hd hl.le 0 ↔ a = origin hd hl.le := by
  constructor
  · intro h
    rcases (le_mono hd hl (Nat.zero_le _)).mp h.le with he|he|he
    · exact (h.ne he).elim
    · exact he
    · exact (h.ne he).elim
  rintro rfl
  exact lt_of_le_of_ne (origin_le_constant hd hl) (mono_ne hd hl (Nat.zero_le _)).symm

theorem covers_constant {a : Classes (hilbert d e)} :
    a ⋖ monoClass hd hl.le 0 ↔ a = origin hd hl.le := by
  refine ⟨fun h ↦ (below_constant hd hl).mp h.lt,?_⟩
  rintro rfl
  exact ⟨(below_constant hd hl).mpr rfl,
    fun _ ha hb ↦ ha.ne ((below_constant hd hl).mp hb).symm⟩

theorem constant_lt (hr : r ≤ d-2) (hp : 0 < r) :
    monoClass hd hl.le 0 < monoClass hd hl.le r :=
  lt_of_le_of_ne (to_constant hd hl hr) (mt (mono_inj hd hl (Nat.zero_le _) hr).mp hp.ne)

theorem below_mono (hr : r ≤ d-2) {a : Classes (hilbert d e)}
    (ha : a < monoClass hd hl.le r) : a ≤ monoClass hd hl.le 0 := by
  rcases (le_mono hd hl hr).mp ha.le with h|rfl|rfl
  · exact (ha.ne h).elim
  · exact origin_le_constant hd hl
  exact le_rfl

theorem covers_mono (hr : r ≤ d-2) (hp : 0 < r) {a : Classes (hilbert d e)} :
    a ⋖ monoClass hd hl.le r ↔ a = monoClass hd hl.le 0 := by
  constructor
  · intro h
    exact (below_mono hd hl hr h.lt).eq_or_lt.resolve_right
      (fun ht ↦ h.2 ht (constant_lt hd hl hr hp))
  rintro rfl
  exact ⟨constant_lt hd hl hr hp,fun _ ha hb ↦ ha.not_ge (below_mono hd hl hr hb)⟩

end FiniteHilbert.LongScalar
