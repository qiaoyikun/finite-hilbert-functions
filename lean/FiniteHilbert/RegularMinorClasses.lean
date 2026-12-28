import FiniteHilbert.RegularMinorSystems

/-! Recognition on the quotient by algebra isomorphism, in both polarities. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

variable {m : ℕ} {a b : Classes [1,n,2]} {x y : Classes [1,n,m]}

theorem classes_iff (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (hg : b ∉ locus n) :
    a = b ↔ Simultaneous A B := by
  rw [class_tensor ha hb,simultaneous_iff (mt (in_locus hb).mpr hg)]

theorem dual_classes_iff (hx : DualPair a x) (hy : DualPair b y)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (hg : b ∉ locus n) :
    x = y ↔ Simultaneous A B := by
  rw [← classes_iff ha hb hg]
  constructor
  · rintro rfl; exact hx.symm.unique hy.symm
  rintro rfl; exact hx.unique hy

end FiniteHilbert.SymSq.Minors
