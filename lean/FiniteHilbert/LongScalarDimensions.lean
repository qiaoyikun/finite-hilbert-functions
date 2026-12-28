import FiniteHilbert.LongScalarHasse
import FiniteHilbert.LongScalarRank
import FiniteHilbert.RootRepresentatives

/-!
# The four possible presentation orbit dimensions

Saturate the uniform bounds by chains through a two-point polynomial.
This also treats d = 2, 3 where only the first levels occur.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}
open FiniteHilbert.Presentation

variable (hd : 2 ≤ d) (hl : d < e)

include hd hl in
theorem limits (a : Classes (hilbert d e)) :
    e-d+1 ≤ fiberDimension a ∧ fiberDimension a ≤ min e (e-d+1+3) := by
  obtain ⟨t,rfl⟩ := onto hd hl.le a
  let B := frame hd hl.le
  let C := ScalarTail.chart B (rows t) hd hl.le
  have hr := C.fiber_rank (embDim_eq hd) (model hd hl.le t).property
  rw [ScalarTail.test_rank] at hr
  change fiberDimension (point hd hl.le t) = _ at hr
  rw [hr]
  exact ⟨ScalarTail.rank_lower B _ hd hl.le,
    le_min (ScalarTail.rank_upper B _ hd hl.le) (rank_controls B _ hd hl.le)⟩

theorem pair_many (hr : 2 ≤ r) : ¬Constant (pair r 1) := by
  have hc := pair_count (show Valid r 1 from ⟨by decide,by omega⟩)
  intro h
  have he := (constant_iff (by omega : 0 < r)).mp h
  omega

theorem first_simple (hr : 2 ≤ r) : 1 ∈ exponents (pair r 1) := by
  let a : Fin r := ⟨0,by omega⟩
  have hb : BinaryForms.block (pair r 1) a = {a} := by
    ext j
    rw [mem_block,Finset.mem_singleton,Fin.ext_iff]
    simp [pair,a,Nat.lt_one_iff]
  exact mem_exponents.mpr (.inr ⟨a,by rw [mult,hb,Finset.card_singleton]⟩)

theorem higher (hn : 2 ≤ d-2) (hp : 0 < r) (hr : r ≤ d-2) :
    ∃ a, monoClass hd hl.le r < a := by
  by_cases h : r = 1
  · subst r
    exact ⟨_,exponent_lt hd hl hn (pair_many le_rfl) (first_simple le_rfl)⟩
  exact ⟨_,exponent_lt hd hl hr (pair_many (by omega : 2 ≤ r)) (mem_exponents.mpr (.inl rfl))⟩

theorem rise :
    fiberDimension (origin hd hl.le) < fiberDimension (monoClass hd hl.le 0) :=
  fiberDimension_strictMono _ ((below_constant hd hl).mpr rfl)

theorem dim_mono (hp : 0 < r) (hr : r ≤ d-2) :
    fiberDimension (monoClass hd hl.le r) = e-d+1+2 := by
  have hm := fiberDimension_strictMono (hilbert d e)
  have hz := (limits hd hl (origin hd hl.le)).1
  have h := rise hd hl
  have hc := hm (constant_lt hd hl hr hp)
  have hb := limits hd hl (monoClass hd hl.le r)
  by_cases hn : 2 ≤ d-2
  · obtain ⟨a,ha⟩ := higher hd hl hn hp hr
    have ht := hm ha
    have hu := limits hd hl a
    omega
  omega

theorem dim_constant : fiberDimension (monoClass hd hl.le 0) = e-d+1+1 := by
  have hz := (limits hd hl (origin hd hl.le)).1
  have h := rise hd hl
  have hc := limits hd hl (monoClass hd hl.le 0)
  by_cases hn : 1 ≤ d-2
  · have ht := fiberDimension_strictMono _ (constant_lt hd hl hn Nat.one_pos)
    rw [dim_mono hd hl Nat.one_pos hn] at ht
    omega
  omega

theorem dim_zero : fiberDimension (origin hd hl.le) = e-d+1 := by
  have hz := (limits hd hl (origin hd hl.le)).1
  have h := rise hd hl
  rw [dim_constant hd hl] at h
  omega

theorem dim_many (hr : r ≤ d-2) (hu : ¬Constant u) :
    fiberDimension (algebra hd hl.le u) = e-d+1+3 := by
  have ht := fiberDimension_strictMono _ (exponent_lt hd hl hr hu (mem_exponents.mpr (.inl rfl)))
  rw [dim_mono hd hl (positive hu) hr] at ht
  have hb := (limits hd hl (algebra hd hl.le u)).2
  omega

end FiniteHilbert.LongScalar
