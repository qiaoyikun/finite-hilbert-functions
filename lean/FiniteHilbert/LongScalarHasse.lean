import FiniteHilbert.LongScalarLow

/-! Hasse covers at any polynomial with at least two distinct finite roots. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem positive (hu : ¬Constant u) : 0 < r := by
  by_contra! hn
  exact hu (fun i _ ↦ by have := i.isLt; omega)

theorem exponent_lt (hr : r ≤ d-2) (hu : ¬Constant u) {j : ℕ} (hj : j ∈ exponents u) :
    monoClass hd hl.le j < algebra hd hl.le u := by
  have hn := (exponent_bounds (positive hu) hj).2.trans hr
  exact lt_of_le_of_ne (exponent_le hd hl hr hj)
    (fun h ↦ hu ((mono_eq hd hl hr hn).mp h.symm).2)

theorem between (hr : r ≤ d-2)
    {a : Classes (hilbert d e)} (h : a < algebra hd hl.le u) :
    ∃ j ∈ exponents u, a ≤ monoClass hd hl.le j := by
  have hm : r ∈ exponents u := mem_exponents.mpr (.inl rfl)
  rcases (le_algebra hd hl hr).mp h.le with he|rfl|rfl|⟨j,hj,rfl⟩
  · exact (h.ne he).elim
  · exact ⟨_,hm,least hd hl _⟩
  · exact ⟨_,hm,to_constant hd hl hr⟩
  exact ⟨_,hj,le_rfl⟩

theorem covers (hr : r ≤ d-2) (hu : ¬Constant u) {a : Classes (hilbert d e)} :
    a ⋖ algebra hd hl.le u ↔ ∃ j ∈ exponents u, a = monoClass hd hl.le j := by
  constructor
  · intro h
    obtain ⟨j,hj,ha⟩ := between hd hl hr h.lt
    exact ⟨j,hj,ha.eq_or_lt.resolve_right fun ht ↦ h.2 ht (exponent_lt hd hl hr hu hj)⟩
  rintro ⟨j,hj,rfl⟩
  refine ⟨exponent_lt hd hl hr hu hj,?_⟩
  intro b ha hb
  obtain ⟨k,hk,hb'⟩ := between hd hl hr hb
  obtain ⟨hp,hj'⟩ := exponent_bounds (positive hu) hj
  have hk' := (exponent_bounds (positive hu) hk).2.trans hr
  exact (constant_lt hd hl (hj'.trans hr) hp).not_ge (below_mono hd hl hk' (ha.trans_le hb'))

theorem mono_cover (hr : r ≤ d-2) (hu : ¬Constant u) {j : ℕ} (hj : j ≤ d-2) :
    monoClass hd hl.le j ⋖ algebra hd hl.le u ↔ j ∈ exponents u := by
  rw [covers hd hl hr hu]
  constructor
  · rintro ⟨i,hi,h⟩
    rwa [(mono_inj hd hl hj ((exponent_bounds (positive hu) hi).2.trans hr)).mp h]
  exact fun h ↦ ⟨j,h,rfl⟩

end FiniteHilbert.LongScalar
