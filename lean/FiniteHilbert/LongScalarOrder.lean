import FiniteHilbert.LongScalarNecessary
import FiniteHilbert.LongScalarRatios
import FiniteHilbert.LongScalarCollapse
import FiniteHilbert.LongScalarIsolation

/-! Complete order test on actual algebra classes. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem exponent_le (hr : r ≤ d-2) {j : ℕ} (hj : j ∈ exponents u) :
    monoClass hd hl.le j ≤ algebra hd hl.le u := by
  rcases mem_exponents.mp hj with rfl|⟨i,rfl⟩
  · exact coalesce hd hl hr u
  exact isolate_le hd hl hr u i

theorem constant_le (hr : r ≤ d-2) (u : Vec r) :
    monoClass hd hl.le 0 ≤ algebra hd hl.le u :=
  (to_constant hd hl hr).trans (coalesce hd hl hr u)

theorem least (a : Classes (hilbert d e)) : origin hd hl.le ≤ a := by
  rcases normal hd hl a with rfl|⟨r,hr,u,rfl⟩
  · exact le_rfl
  exact (origin_le_constant hd hl).trans (constant_le hd hl hr u)

theorem le_origin {a : Classes (hilbert d e)} :
    a ≤ origin hd hl.le ↔ a = origin hd hl.le :=
  ⟨minimal hd hl,fun h ↦ h.le⟩

theorem le_mono (hr : r ≤ d-2) {a : Classes (hilbert d e)} :
    a ≤ monoClass hd hl.le r ↔
      a = monoClass hd hl.le r ∨ a = origin hd hl.le ∨ a = monoClass hd hl.le 0 := by
  refine ⟨mono_necessary hd hl hr,?_⟩
  rintro (rfl|rfl|rfl)
  · exact le_rfl
  · exact least hd hl _
  exact to_constant hd hl hr

theorem le_algebra (hr : r ≤ d-2) {a : Classes (hilbert d e)} :
    a ≤ algebra hd hl.le u ↔
      a = algebra hd hl.le u ∨ a = origin hd hl.le ∨ a = monoClass hd hl.le 0 ∨
      ∃ j ∈ exponents u, a = monoClass hd hl.le j := by
  refine ⟨necessary hd hl hr,?_⟩
  rintro (rfl|rfl|rfl|⟨j,hj,rfl⟩)
  · exact le_rfl
  · exact least hd hl _
  · exact constant_le hd hl hr u
  exact exponent_le hd hl hr hj

theorem mono_inj (hr : r ≤ d-2) (hs : l ≤ d-2) :
    monoClass hd hl.le r = monoClass hd hl.le l ↔ r = l :=
  ⟨same_length hd hl hr hs,by rintro rfl; rfl⟩

theorem mono_eq (hr : r ≤ d-2) (hs : l ≤ d-2) :
    algebra hd hl.le u = monoClass hd hl.le l ↔ r = l ∧ Constant u := by
  constructor
  · intro he
    have hh := same_length hd hl hr hs he
    subst l
    obtain ⟨τ,w,ρ,_,h⟩ := (algebra_eq hd hl hr).mp he.symm
    have hw (i) : u i = τ := by simpa using h (ρ.symm i)
    exact ⟨rfl,fun i j ↦ (hw i).trans (hw j).symm⟩
  rintro ⟨rfl,h⟩
  exact algebra_constant hd hl hr h

end FiniteHilbert.LongScalar
